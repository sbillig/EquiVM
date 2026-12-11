import Reasoning.Reach
import Proofs.HegotaVerifyAccount.Bytecode
import Proofs.HegotaVerifyAccount.Blocks

/-!
# End-to-End Hegota (`hegota-devnet-0`) Contract Proofs

Proves full `Ξ`-level specifications for:
1. `verifyAccountBytecode`: an EIP-8141 `VERIFY` frame smart account that reads `sigHash`
   via `TXPARAM(0x08)`, checks `HASCLAIM(trustedVerifier, key, sigHash)`, and halts via
   `APPROVE(0, 0, 0x2)` on success or `REVERT(0, 0)` on failure.
   - `verifyAccount_approves_of_claim` (`RDFrame` + `RDFrame.approveExec` + `RDapproveXi`)
   - `verifyAccount_reverts_of_no_claim` (generated disassembly-backed
     `Blocks.verifyAccount_block_0_fallthrough` + `Blocks.verifyAccount_block_12` + `RDrevXi`)
   - `verifyAccount_reverts_of_wrong_codeOwner` (generated disassembly-backed
     `Blocks.verifyAccount_block_0_taken` + `Blocks.verifyAccount_block_15` +
     `RD.approveRevertStatic` + `RDrevXi`)
2. `approveExecImplCode` and `delegateProxyCode`: nested `DELEGATECALL` → `APPROVE(0, 0, 0x2)`
   exercising `frameTx` propagation through `Θ` and `RDFrame.delegatecall`.
3. `rotateDelegateCode`: official halting EIP-7851 `SETSELFDELEGATE` (`0xA7`) scheduling a
   pending delegation rotation via `RD.setselfdelegate` + `RDsetSelfDelegateXi`.
4. `ecrec_rejects_rotated_account_without_vouch`: EIP-8151 `Ξ_ECREC` rejecting an account with
   an ECDSA-disabled (`0xef0101`) delegation when unvouched.

Every theorem in this module and in `Bytecode`/`Blocks` uses only the standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, zero `native_decide`).
-/

namespace Proofs.HegotaVerifyAccount

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach Proofs.HegotaVerifyAccount.Blocks

/-- Trusted verifier address hardcoded in `verifyAccountBytecode` (`0x0000...abcd`). -/
def trustedVerifierWord : UInt256 := UInt256.ofNat 0xabcd

/-- Implementation address used by `delegateProxyCode` (`0x0000...4444`). -/
def approveImplAddr : AccountAddress := AccountAddress.ofUInt256 (UInt256.ofNat 0x4444)

/-- Minimal delegatee implementation that approves execution (`APPROVE(0, 0, 0x2)`, 5 bytes):
    ```
    pc 0: 60 02       PUSH1 0x02
    pc 2: 5f          PUSH0
    pc 3: 5f          PUSH0
    pc 4: aa          APPROVE
    ```
-/
def approveExecImplCode : ByteArray :=
  ByteArray.mk #[0x60, 0x02, 0x5f, 0x5f, 0xaa]

/-- Minimal `DELEGATECALL` proxy (13 bytes) delegating to `approveImplAddr` and halting via `STOP`:
    ```
    pc  0: 5f          PUSH0           -- outSize = 0
    pc  1: 5f          PUSH0           -- outOffset = 0
    pc  2: 5f          PUSH0           -- inSize = 0
    pc  3: 5f          PUSH0           -- inOffset = 0
    pc  4: 61 44 44    PUSH2 0x4444    -- target = approveImplAddr
    pc  7: 61 c3 50    PUSH2 50000     -- gas = 50000
    pc 10: f4          DELEGATECALL    -- [ok]
    pc 11: 50          POP             -- []
    pc 12: 00          STOP
    ```
-/
def delegateProxyCode : ByteArray :=
  ByteArray.mk #[
    0x5f, 0x5f, 0x5f, 0x5f,
    0x61, 0x44, 0x44,
    0x61, 0xc3, 0x50,
    0xf4,
    0x50,
    0x00
  ]

/-- Rotation target address used by `rotateDelegateCode` (`0x0000...3333`). -/
def rotateTargetAddr : AccountAddress := AccountAddress.ofUInt256 (UInt256.ofNat 0x3333)

/-- Minimal EIP-7851 delegation-rotation contract (4 bytes):
    ```
    pc 0: 61 33 33    PUSH2 0x3333     -- target = rotateTargetAddr
    pc 3: a7          SETSELFDELEGATE  -- halts with empty return data and records pending delegation
    ```
-/
def rotateDelegateCode : ByteArray :=
  ByteArray.mk #[0x61, 0x33, 0x33, 0xa7]

section Disassembly

open EVM.Disassembly Reasoning.Disassembly

private noncomputable def approveExecImplTree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf approveExecImplCode [])

private theorem approveExecImpl_decodes {t : Nat} {s : List Instr}
    (h : approveExecImplTree.get? t = some s) :
    Decodes approveExecImplCode (fun _ => ⟨0⟩) (UInt256.ofNat t) s := by
  have hc : Checked approveExecImplCode.data.toList (approveExecImplTree.flat []) := by decide +kernel
  exact decodes_tree hc (eq_filled (by decide +kernel) _) h

private noncomputable def delegateProxyTree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf delegateProxyCode [])

private theorem delegateProxy_decodes {t : Nat} {s : List Instr}
    (h : delegateProxyTree.get? t = some s) :
    Decodes delegateProxyCode (fun _ => ⟨0⟩) (UInt256.ofNat t) s := by
  have hc : Checked delegateProxyCode.data.toList (delegateProxyTree.flat []) := by decide +kernel
  exact decodes_tree hc (eq_filled (by decide +kernel) _) h

private noncomputable def rotateDelegateTree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf rotateDelegateCode [])

private theorem rotateDelegate_decodes {t : Nat} {s : List Instr}
    (h : rotateDelegateTree.get? t = some s) :
    Decodes rotateDelegateCode (fun _ => ⟨0⟩) (UInt256.ofNat t) s := by
  have hc : Checked rotateDelegateCode.data.toList (rotateDelegateTree.flat []) := by decide +kernel
  exact decodes_tree hc (eq_filled (by decide +kernel) _) h

end Disassembly

private theorem txParam_sigHash {ftx : FrameTxContext} {frame : FrameInfo}
    {blobCount sg : ℕ}
    (hframe : ftx.currentFrame? = some frame)
    (hnotproof : frame.mode ≠ .proof) :
    ftx.txParam blobCount sg (UInt256.ofNat 0x08) = some ftx.sigHash := by
  have hpf : ftx.isProofFrame = false := by
    unfold FrameTxContext.isProofFrame
    rw [hframe]
    cases hm : frame.mode with
    | proof => exact absurd hm hnotproof
    | default => simp [hm]; decide
    | verify => simp [hm]; decide
    | sender => simp [hm]; decide
  have h8 : (UInt256.ofNat 0x08).toNat = 8 := by decide
  simp [FrameTxContext.txParam, hpf, h8]

/-- **VerifyAccount (claim present):**
    When `trustedVerifier` has attested to `(key, ftx.sigHash)` in a Hegota non-proof frame
    targeting `ftx.sender` with execution approval enabled, `verifyAccountBytecode` either runs
    out of gas or succeeds with unchanged `σ`, empty output, `senderApproved = true`, and
    unchanged `stateGasLeft`. -/
theorem verifyAccount_approves_of_claim
    {fork : Fork} {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {ftx : FrameTxContext} {frame : FrameInfo}
    (hcode : I.code = verifyAccountBytecode)
    (hfork : fork ≥ .hegota)
    (hftx : I.frameTx = some ftx)
    (hframe : ftx.currentFrame? = some frame)
    (hnotproof : frame.mode ≠ .proof)
    (htarget : I.codeOwner = frame.resolvedTarget)
    (hsender : frame.resolvedTarget = ftx.sender)
    (hallowed : approveScopeAllowed frame.flags APPROVE_EXECUTION)
    (hnotapp : A.approval.senderApproved = false)
    (hclaim : ftx.hasClaim trustedVerifierWord
        (uInt256OfByteArray (I.calldata.readBytes 0 32)) ftx.sigHash = some ⟨1⟩) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (A' : Substate),
        Ξ fork σ σ₀ g.toUInt256 A I = .ok (.success (σ, g', A') ByteArray.empty) ∧
        A'.approval = { A.approval with senderApproved := true } ∧
        A'.stateGasLeft = A.stateGasLeft := by
  have htx : ftx.txParam I.blobVersionedHashes.length A.stateGasLeft (UInt256.ofNat 0x08) =
      some ftx.sigHash :=
    txParam_sigHash hframe hnotproof
  have r0 := RDFrame.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  have d0 := Proofs.HegotaVerifyAccount.Bytecode.decodes_code (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 0x08) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.txparam hfork hftx htx d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 trustedVerifierWord d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.hasclaim hfork hftx hclaim d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 15) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.jumpi_taken d7.head (by decide)
    (Proofs.HegotaVerifyAccount.Bytecode.jumpdest_code (t := 15) rfl rfl) (by evm_ov)
  have d15 := Proofs.HegotaVerifyAccount.Bytecode.decodes_code (t := 15) rfl
  have r9 := r8.jumpdest d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r10 := r9.push1 APPROVE_EXECUTION d16.head (by evm_ov)
  have d18 := d16.next 2 rfl
  have r11 := r10.push0 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r12 := r11.push0 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have rApp := r12.approveExec hfork hftx hframe hnotproof d20.head htarget hallowed hnotapp
    hsender (by evm_ov)
  rw [show (⟨0⟩ : UInt256).toNat = 0 from rfl, byteArray_readWithPadding_zero] at rApp
  exact RDapproveXi hcode rApp

/-- **VerifyAccount (claim absent):**
    Composes the automatically generated disassembly-backed
    `Blocks.verifyAccount_block_0_fallthrough` and `Blocks.verifyAccount_block_12` summaries
    to prove that when the claim is missing, `verifyAccountBytecode` either runs out of gas
    or reverts. -/
theorem verifyAccount_reverts_of_no_claim
    {fork : Fork} {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {ftx : FrameTxContext} {frame : FrameInfo}
    (hcode : I.code = verifyAccountBytecode)
    (hfork : fork ≥ .hegota)
    (hftx : I.frameTx = some ftx)
    (hframe : ftx.currentFrame? = some frame)
    (hnotproof : frame.mode ≠ .proof)
    (hnoclaim : ftx.hasClaim trustedVerifierWord
        (uInt256OfByteArray (I.calldata.readBytes 0 32)) ftx.sigHash = some ⟨0⟩) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (o : ByteArray),
        Ξ fork σ σ₀ g.toUInt256 A I = .ok (.revert g' o) := by
  have htx : txParamOpt I 0 (UInt256.ofNat 8) = some ftx.sigHash := by
    simp [txParamOpt, hftx, txParam_sigHash hframe hnotproof]
  have hhc : hasClaimOpt I (UInt256.ofNat 43981)
      (uInt256OfByteArray (I.calldata.readBytes (⟨0⟩ : UInt256).toNat 32))
      ((txParamOpt I 0 (UInt256.ofNat 8)).getD ⟨0⟩) = some ⟨0⟩ := by
    have h0 : (⟨0⟩ : UInt256).toNat = 0 := rfl
    rw [h0, htx]
    simpa [hasClaimOpt, hftx, trustedVerifierWord] using hnoclaim
  have hhcIsSome : (hasClaimOpt I (UInt256.ofNat 43981)
      (uInt256OfByteArray (I.calldata.readBytes (⟨0⟩ : UInt256).toNat 32))
      ((txParamOpt I 0 (UInt256.ofNat 8)).getD ⟨0⟩)).isSome = true := by
    rw [hhc]; rfl
  have hhcZero : (hasClaimOpt I (UInt256.ofNat 43981)
      (uInt256OfByteArray (I.calldata.readBytes (⟨0⟩ : UInt256).toNat 32))
      ((txParamOpt I 0 (UInt256.ofNat 8)).getD ⟨0⟩)).getD ⟨0⟩ = UInt256.ofNat 0 := by
    rw [hhc]; rfl
  have r0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  have r12 := verifyAccount_block_0_fallthrough (by decide) hfork
    (by simp [htx]) hhcIsSome hhcZero r0
  have rRev := verifyAccount_block_12 (by decide) r12
  exact RDrevXi hcode rRev

/-- **VerifyAccount (wrong `codeOwner`, e.g. invoked via `CALL`):**
    Even when the claim is valid, composing the generated disassembly-backed
    `Blocks.verifyAccount_block_0_taken` and `Blocks.verifyAccount_block_15` summaries with
    `RD.approveRevertStatic` proves that `APPROVE` reverts whenever
    `I.codeOwner ≠ frame.resolvedTarget`. -/
theorem verifyAccount_reverts_of_wrong_codeOwner
    {fork : Fork} {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {ftx : FrameTxContext} {frame : FrameInfo}
    (hcode : I.code = verifyAccountBytecode)
    (hfork : fork ≥ .hegota)
    (hftx : I.frameTx = some ftx)
    (hframe : ftx.currentFrame? = some frame)
    (hnotproof : frame.mode ≠ .proof)
    (hwrong : I.codeOwner ≠ frame.resolvedTarget)
    (hclaim : ftx.hasClaim trustedVerifierWord
        (uInt256OfByteArray (I.calldata.readBytes 0 32)) ftx.sigHash = some ⟨1⟩) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (o : ByteArray),
        Ξ fork σ σ₀ g.toUInt256 A I = .ok (.revert g' o) := by
  have htx : txParamOpt I 0 (UInt256.ofNat 8) = some ftx.sigHash := by
    simp [txParamOpt, hftx, txParam_sigHash hframe hnotproof]
  have hhc : hasClaimOpt I (UInt256.ofNat 43981)
      (uInt256OfByteArray (I.calldata.readBytes (⟨0⟩ : UInt256).toNat 32))
      ((txParamOpt I 0 (UInt256.ofNat 8)).getD ⟨0⟩) = some ⟨1⟩ := by
    have h0 : (⟨0⟩ : UInt256).toNat = 0 := rfl
    rw [h0, htx]
    simpa [hasClaimOpt, hftx, trustedVerifierWord] using hclaim
  have hhcIsSome : (hasClaimOpt I (UInt256.ofNat 43981)
      (uInt256OfByteArray (I.calldata.readBytes (⟨0⟩ : UInt256).toNat 32))
      ((txParamOpt I 0 (UInt256.ofNat 8)).getD ⟨0⟩)).isSome = true := by
    rw [hhc]; rfl
  have hhcNeZero : (hasClaimOpt I (UInt256.ofNat 43981)
      (uInt256OfByteArray (I.calldata.readBytes (⟨0⟩ : UInt256).toNat 32))
      ((txParamOpt I 0 (UInt256.ofNat 8)).getD ⟨0⟩)).getD ⟨0⟩ ≠ UInt256.ofNat 0 := by
    rw [hhc]; decide
  have r0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  have r15 := verifyAccount_block_0_taken (by decide) hfork
    (by simp [htx]) hhcIsSome hhcNeZero r0
  have r20 := verifyAccount_block_15 (by decide) r15
  have rRev := r20.approveRevertStatic hfork hftx hframe hnotproof (by decide) (Or.inl hwrong) (by decide)
  exact RDrevXi hcode rRev

/-- **Delegatee implementation (`approveExecImplCode`):**
    Executes `PUSH1 0x02; PUSH0; PUSH0; APPROVE` and either runs out of gas or succeeds
    with unchanged `σ`, `senderApproved = true`, unchanged `stateGasLeft`, and empty output. -/
theorem approveExecImpl_approves
    {fork : Fork} {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {ftx : FrameTxContext} {frame : FrameInfo}
    (hcode : I.code = approveExecImplCode)
    (hfork : fork ≥ .hegota)
    (hftx : I.frameTx = some ftx)
    (hframe : ftx.currentFrame? = some frame)
    (hnotproof : frame.mode ≠ .proof)
    (htarget : I.codeOwner = frame.resolvedTarget)
    (hsender : frame.resolvedTarget = ftx.sender)
    (hallowed : approveScopeAllowed frame.flags APPROVE_EXECUTION)
    (hnotapp : A.approval.senderApproved = false) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (A' : Substate),
        Ξ fork σ σ₀ g.toUInt256 A I = .ok (.success (σ, g', A') ByteArray.empty) ∧
        A'.approval = { A.approval with senderApproved := true } ∧
        A'.stateGasLeft = A.stateGasLeft := by
  have r0 := RDFrame.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  have d0 := approveExecImpl_decodes (t := 0) rfl
  have r1 := r0.push1 APPROVE_EXECUTION d0.head (by evm_ov)
  have d2 := d0.next 2 rfl
  have r2 := r1.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r3 := r2.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have rApp := r3.approveExec hfork hftx hframe hnotproof d4.head htarget hallowed hnotapp
    hsender (by evm_ov)
  rw [show (⟨0⟩ : UInt256).toNat = 0 from rfl, byteArray_readWithPadding_zero] at rApp
  exact RDapproveXi hcode rApp

/-- Helper: inserting an existing value back into an `AccountMap` is a no-op. -/
private theorem accountMap_insert_self (σ : AccountMap) (k : AccountAddress) (v : Account)
    (h : σ.get? k = some v) : σ.insert k v = σ := by
  apply Std.ExtTreeMap.ext_getElem?
  intro x
  by_cases hkx : k = x
  · subst hkx
    rw [Std.ExtTreeMap.getElem?_insert_self]
    simpa [Std.ExtTreeMap.get?_eq_getElem?] using h.symm
  · rw [Std.ExtTreeMap.getElem?_insert]
    simp [Std.LawfulEqCmp.compare_eq_iff_eq, hkx]

/-- Helper: zero-value ETH transfer in `Θ` leaves `σ` unchanged. -/
private theorem sendEth_zero_eq (σ : AccountMap) (s r : AccountAddress) :
    (let σ'₁ : AccountMap := match σ.get? r with
        | none => if (({ val := 0 } : UInt256) != UInt256.ofNat 0) = true then
            σ.insert r { (default : Account) with balance := { val := 0 } }
          else σ
        | some acc => σ.insert r { (acc : Account) with balance := acc.balance + { val := 0 } }
      match σ'₁.get? s with
        | none => σ'₁
        | some acc => σ'₁.insert s { (acc : Account) with balance := acc.balance - { val := 0 } }) = σ := by
  have hzeroBne : ((({ val := 0 } : UInt256) != UInt256.ofNat 0) = true) = False := by decide
  have hadd0 : ∀ (acc : Account), { acc with balance := acc.balance + { val := 0 } } = acc := by
    intro acc
    cases acc with
    | mk p ts =>
      cases p with
      | mk n b st c =>
        have hb : b + ({ val := 0 } : UInt256) = b := by
          cases b with
          | mk v =>
            apply congrArg UInt256.mk
            exact Fin.ext (by simp)
        simp [hb]
  have hsub0 : ∀ (acc : Account), { acc with balance := acc.balance - { val := 0 } } = acc := by
    intro acc
    cases acc with
    | mk p ts =>
      cases p with
      | mk n b st c =>
        have hb : b - ({ val := 0 } : UInt256) = b := by
          cases b with
          | mk v =>
            apply congrArg UInt256.mk
            exact Fin.ext (by simp)
        simp [hb]
  cases hr : σ.get? r with
  | none =>
      dsimp only
      simp only [hzeroBne, ite_false]
      cases hs : σ.get? s with
      | none => rfl
      | some acc =>
          dsimp only
          rw [hsub0 acc]
          exact accountMap_insert_self σ s acc hs
  | some accR =>
      dsimp only
      have hσ1 : σ.insert r { accR with balance := accR.balance + { val := 0 } } = σ := by
        rw [hadd0 accR]
        exact accountMap_insert_self σ r accR hr
      simp only [hσ1]
      cases hs : σ.get? s with
      | none => rfl
      | some accS =>
          dsimp only
          rw [hsub0 accS]
          exact accountMap_insert_self σ s accS hs

/-- **Nested `DELEGATECALL` → `APPROVE` (`delegateProxyCode` → `approveExecImplCode`):**
    Proves at the `Ξ` level that `delegateProxyCode` propagates `I.frameTx` through `DELEGATECALL`
    (`Θ`) into `approveExecImplCode`, preserving `codeOwner = frame.resolvedTarget` and
    returning the callee's updated approval state (`senderApproved := true`, or unchanged
    if the inner call ran out of gas) with unchanged `σ` and `stateGasLeft`. -/
theorem delegateProxy_approves_via_delegatecall
    {fork : Fork} {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {ftx : FrameTxContext} {frame : FrameInfo}
    (hcode : I.code = delegateProxyCode)
    (hfork : fork ≥ .hegota)
    (hftx : I.frameTx = some ftx)
    (hframe : ftx.currentFrame? = some frame)
    (hnotproof : frame.mode ≠ .proof)
    (htarget : I.codeOwner = frame.resolvedTarget)
    (hsender : frame.resolvedTarget = ftx.sender)
    (hallowed : approveScopeAllowed frame.flags APPROVE_EXECUTION)
    (hnotapp : A.approval.senderApproved = false)
    (hdepth : I.depth.val < 1024)
    (himpl : toExecute fork σ approveImplAddr = .Code approveExecImplCode) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (A' : Substate),
        Ξ fork σ σ₀ g.toUInt256 A I = .ok (.success (σ, g', A') ByteArray.empty) ∧
        (A'.approval = { A.approval with senderApproved := true } ∨ A'.approval = A.approval) ∧
        A'.stateGasLeft = A.stateGasLeft := by
  have r0 := RDFrame.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  have d0 := delegateProxy_decodes (t := 0) rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 0x4444) d4.head (by evm_ov)
  have d7 := d4.next 3 rfl
  have r6 := r5.push2 (UInt256.ofNat 50000) d7.head (by evm_ov)
  have d10 := d7.next 3 rfl
  obtain ⟨σ', z, o, A_in, A_sub, callGas, g'', k', C', hAinApp, hAinSg, hΘ, r7⟩ :=
    r6.delegatecall d10.head hdepth (by evm_ov)
  have d11 := d10.next 1 rfl
  have r8 := r7.pop d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have rStop := r8.stop d12.head (by evm_ov)
  have hXi := RDapproveXi hcode rStop
  -- Analyze the inner `Θ` call to `approveExecImplCode` using `approveExecImpl_approves`
  have hInner :
      σ' = σ ∧
      (A_sub.approval = { A.approval with senderApproved := true } ∨ A_sub.approval = A.approval) ∧
      A_sub.stateGasLeft = A.stateGasLeft := by
    have hΘ' := hΘ
    rw [show AccountAddress.ofUInt256 (UInt256.ofNat 0x4444) = approveImplAddr from rfl, himpl] at hΘ'
    let I_inner : ExecutionEnv :=
      { codeOwner := I.codeOwner, sender := I.sender, gasPrice := (UInt256.ofNat I.gasPrice).toNat,
        calldata := ByteArray.empty.readWithPadding (⟨0⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat,
        source := I.source, weiValue := I.weiValue, depth := I.depth + 1, perm := I.perm,
        code := approveExecImplCode, header := I.header,
        blobVersionedHashes := I.blobVersionedHashes, blocks := I.blocks, frameTx := I.frameTx }
    have hΘ_eval :
        Θ fork σ (initState σ σ₀ g A I).σ₀ A_in I.source I.sender I.codeOwner
          (.Code approveExecImplCode) callGas (UInt256.ofNat I.gasPrice) ⟨0⟩ I.weiValue
          (ByteArray.empty.readWithPadding (⟨0⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat)
          (I.depth + 1) I.header I.blobVersionedHashes I.blocks I.perm I.frameTx =
        (let result : AccountMap × UInt256 × Substate × ByteArray :=
          match Ξ fork σ (initState σ σ₀ g A I).σ₀ callGas A_in I_inner with
          | .error _ => (∅, ⟨0⟩, A_in, .empty)
          | .ok (.revert g' o) => (∅, g', A_in, o)
          | .ok (.success (σStarStar, gStarStar, AStarStar) returnedData) =>
              (σStarStar, gStarStar, AStarStar, returnedData)
         let σ' := if result.1 == ∅ then σ else result.1
         let g' := result.2.1
         let A' := if result.1 == ∅ then A_in else result.2.2.1
         let z := if result.1 == ∅ then false else true
         let o := result.2.2.2
         (σ', g', A', z, o)) := by
      unfold Θ
      exact congrArg (fun x =>
        let result : AccountMap × UInt256 × Substate × ByteArray :=
          match Ξ fork x (initState σ σ₀ g A I).σ₀ callGas A_in I_inner with
          | .error _ => (∅, ⟨0⟩, A_in, .empty)
          | .ok (.revert g' o) => (∅, g', A_in, o)
          | .ok (.success (σStarStar, gStarStar, AStarStar) returnedData) =>
              (σStarStar, gStarStar, AStarStar, returnedData)
        let σ' := if result.1 == ∅ then σ else result.1
        let g' := result.2.1
        let A' := if result.1 == ∅ then A_in else result.2.2.1
        let z := if result.1 == ∅ then false else true
        let o := result.2.2.2
        (σ', g', A', z, o)) (sendEth_zero_eq σ I.source I.codeOwner)
    rw [hΘ_eval] at hΘ'
    have hImplRes := approveExecImpl_approves
      (fork := fork) (σ := σ) (σ₀ := (initState σ σ₀ g A I).σ₀) (A := A_in) (I := I_inner)
      (g := Sat256.ofUInt256 callGas) (ftx := ftx) (frame := frame)
      rfl hfork hftx hframe hnotproof htarget hsender hallowed (by rw [hAinApp]; exact hnotapp)
    have hsat : (Sat256.ofUInt256 callGas).toUInt256 = callGas := by
      simp [Sat256.ofUInt256, Sat256.toUInt256]
    rw [hsat] at hImplRes
    rcases hImplRes with hOOG | ⟨gInner, AInner, hOk, hAppOk, hSgOk⟩
    · rw [hOOG] at hΘ'
      dsimp only at hΘ'
      have hempty : ((∅ : AccountMap) == ∅) = true := rfl
      simp only [hempty, ite_true] at hΘ'
      rcases hΘ' with ⟨rfl, _, rfl, _, _⟩
      exact ⟨rfl, Or.inr hAinApp, hAinSg⟩
    · rw [hOk] at hΘ'
      dsimp only at hΘ'
      by_cases hempty : (σ == ∅) = true
      · simp only [hempty, ite_true] at hΘ'
        rcases hΘ' with ⟨rfl, _, rfl, _, _⟩
        exact ⟨rfl, Or.inr hAinApp, hAinSg⟩
      · simp only [if_neg hempty] at hΘ'
        rcases hΘ' with ⟨rfl, _, rfl, _, _⟩
        refine ⟨rfl, Or.inl ?_, ?_⟩
        · rw [hAppOk, hAinApp]
        · rw [hSgOk, hAinSg]
  rcases hXi with hOOG | ⟨g', A', hOk, hApp, hSg⟩
  · exact Or.inl hOOG
  · refine Or.inr ⟨g', A', ?_, ?_, ?_⟩
    · rw [hInner.1] at hOk; exact hOk
    · rw [hApp]; exact hInner.2.1
    · rw [hSg]; exact hInner.2.2

/-- **EIP-7851 delegation rotation (`rotateDelegateCode`):**
    Executing `PUSH2 0x3333; SETSELFDELEGATE` on a delegated account in a non-static, non-proof
    Hegota frame either runs out of gas or halts successfully with unchanged `σ`, empty return
    data, and `I.codeOwner ↦ rotateTargetAddr` recorded in `A'.pendingDelegations`. -/
theorem rotateDelegate_schedules_pending
    {fork : Fork} {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    (hcode : I.code = rotateDelegateCode)
    (hfork : fork ≥ .hegota)
    (hperm : I.perm = true)
    (hnotproof : (I.frameTx.map FrameTxContext.isProofFrame).getD false = false)
    (hdel : isDelegationIndicator ((σ.get? I.codeOwner).option ByteArray.empty (·.code)) = true) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (A' : Substate) (pend : Batteries.RBMap AccountAddress AccountAddress compare),
        Ξ fork σ σ₀ g.toUInt256 A I = .ok (.success (σ, g', A') ByteArray.empty) ∧
        A'.pendingDelegations = pend.insert I.codeOwner rotateTargetAddr := by
  have r0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  have d0 := rotateDelegate_decodes (t := 0) rfl
  have r1 := r0.push2 (UInt256.ofNat 0x3333) d0.head (by evm_ov)
  have d3 := d0.next 3 rfl
  have hnz : (AccountAddress.ofUInt256 (UInt256.ofNat 0x3333)).val ≠ 0 := by decide
  have rDone := r1.setselfdelegate hfork hperm hnotproof hdel hnz d3.head (by evm_ov)
  exact RDsetSelfDelegateXi hcode rDone

/-- **EIP-8151 `ecRecover` rejection for EIP-7851 rotated accounts:**
    Once an account has rotated via EIP-7851 to an ECDSA-disabled (`0xef0101`) delegation
    pointing to `rotateTargetAddr`, `Ξ_ECREC` under Hegota rejects any unvouched signature
    recovering to that account (returning empty output while charging `3000 + extraCost` gas
    and warming `recovered`). -/
theorem ecrec_rejects_rotated_account_without_vouch
    {fork : Fork} {σ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}
    {pubKey : ByteArray} {acc : Account}
    (hfork : fork ≥ .hegota)
    (hgas : 3000 + eip8151CodeCheckCost A
      (AccountAddress.ofNat (fromByteArrayBigEndian ((KEC pubKey).extract 12 32))) ≤ g.toNat)
    (hv_ge : 27 ≤ fromByteArrayBigEndian (I.calldata.readBytes 32 32))
    (hv_le : fromByteArrayBigEndian (I.calldata.readBytes 32 32) ≤ 28)
    (hr_nz : fromByteArrayBigEndian (I.calldata.readBytes 64 32) ≠ 0)
    (hr_lt : fromByteArrayBigEndian (I.calldata.readBytes 64 32) < secp256k1n)
    (hs_nz : fromByteArrayBigEndian (I.calldata.readBytes 96 32) ≠ 0)
    (hs_lt : fromByteArrayBigEndian (I.calldata.readBytes 96 32) < secp256k1n)
    (hrec : ECDSARECOVER (I.calldata.readBytes 0 32)
      ⟨#[.ofNat (fromByteArrayBigEndian (I.calldata.readBytes 32 32)) - 27]⟩
      (I.calldata.readBytes 64 32) (I.calldata.readBytes 96 32) = .ok pubKey)
    (hacc : σ.get? (AccountAddress.ofNat (fromByteArrayBigEndian ((KEC pubKey).extract 12 32))) =
      some acc)
    (hcode : acc.code = ecdsaDisabledDelegationIndicator rotateTargetAddr)
    (hnovouch : eip8151IsVouched σ
      (AccountAddress.ofNat (fromByteArrayBigEndian ((KEC pubKey).extract 12 32)))
      (I.calldata.readBytes 0 32) (I.calldata.readBytes 32 32)
      (I.calldata.readBytes 64 32) (I.calldata.readBytes 96 32) = false) :
    let recovered := AccountAddress.ofNat (fromByteArrayBigEndian ((KEC pubKey).extract 12 32))
    let extraCost := eip8151CodeCheckCost A recovered
    Ξ_ECREC fork σ g A I =
      (σ, g - .ofNat (3000 + extraCost),
       { A with accessedAccounts := A.accessedAccounts.insert recovered }, .empty) :=
  ecrec_eip8151_disabled_delegation_rejected hfork hgas hv_ge hv_le hr_nz hr_lt hs_nz hs_lt
    hrec hacc hcode hnovouch

end Proofs.HegotaVerifyAccount
