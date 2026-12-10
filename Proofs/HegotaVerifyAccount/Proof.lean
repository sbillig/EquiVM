import Reasoning.Reach
import Proofs.HegotaVerifyAccount.Bytecode
import Proofs.HegotaVerifyAccount.Blocks

/-!
# End-to-End Hegota Contract Proofs

Proves full `Ξ`-level specifications for:
1. `verifyAccountCode`: an EIP-8141 `VERIFY` frame smart account that reads `sigHash`
   via `TXPARAM(0x08)`, checks `HASCLAIM(trustedVerifier, key, sigHash)`, and halts via
   `APPROVE(0, 0, 0x2)` on success or `REVERT(0, 0)` on failure.
   - `verifyAccount_approves_of_claim` (`RDFrame` + `RDFrame.approveExec` + `RDapproveXi`)
   - `verifyAccount_reverts_of_no_claim` (generated `Blocks.verifyAccount_block_0_fallthrough`
     + `Blocks.verifyAccount_block_12` + `RDrevXi`)
   - `verifyAccount_reverts_of_wrong_codeOwner` (generated `Blocks.verifyAccount_block_0_taken`
     + `Blocks.verifyAccount_block_15` + `RD.approveRevertStatic` + `RDrevXi`)
2. `approveExecImplCode` and `delegateProxyCode`: nested `DELEGATECALL` → `APPROVE(0, 0, 0x2)`
   exercising `frameTx` propagation through `Θ` and `RDFrame.delegatecall`.
-/

namespace Proofs.HegotaVerifyAccount

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach Proofs.HegotaVerifyAccount.Blocks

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

private theorem verifyAccount_DJ :
    (D_J verifyAccountCode 0).contains (UInt256.ofNat 15) = true := by
  have hstep_ne : ∀ i i' (acc : Array UInt256) (op : Operation),
      (verifyAccountCode.get? i >>= Ethereum.EVM.parseInstr) = some op →
      op ≠ .JUMPDEST →
      N i op = i' →
      D_J_aux verifyAccountCode i acc = D_J_aux verifyAccountCode i' acc := by
    intro i i' acc op h hne hi'
    rw [D_J_aux]
    split <;> rename_i heq
    · rw [h] at heq; cases heq
    · rw [h] at heq; injection heq with hop; subst hop
      simp [hne, hi']
  have hstep_jd : ∀ i (acc : Array UInt256),
      (verifyAccountCode.get? i >>= Ethereum.EVM.parseInstr) = some .JUMPDEST →
      D_J_aux verifyAccountCode i acc =
        D_J_aux verifyAccountCode (i + 1) (acc.push (UInt256.ofNat i)) := by
    intro i acc h
    rw [D_J_aux]
    split <;> rename_i heq
    · rw [h] at heq; cases heq
    · rw [h] at heq; injection heq with hop; subst hop
      simp [N, argOnNBytesOfInstr]
  have hdone : ∀ i (acc : Array UInt256),
      (verifyAccountCode.get? i >>= Ethereum.EVM.parseInstr) = none →
      D_J_aux verifyAccountCode i acc = acc := by
    intro i acc h
    rw [D_J_aux]
    split <;> rename_i heq
    · rfl
    · rw [h] at heq; cases heq
  have hdj : D_J verifyAccountCode 0 = #[UInt256.ofNat 15] := by
    unfold D_J
    rw [hstep_ne 0 2 #[] (.Push .PUSH1) (by decide) (by decide) (by decide)]
    rw [hstep_ne 2 3 #[] .TXPARAM (by decide) (by decide) (by decide)]
    rw [hstep_ne 3 4 #[] .PUSH0 (by decide) (by decide) (by decide)]
    rw [hstep_ne 4 5 #[] .CALLDATALOAD (by decide) (by decide) (by decide)]
    rw [hstep_ne 5 8 #[] (.Push .PUSH2) (by decide) (by decide) (by decide)]
    rw [hstep_ne 8 9 #[] .HASCLAIM (by decide) (by decide) (by decide)]
    rw [hstep_ne 9 11 #[] (.Push .PUSH1) (by decide) (by decide) (by decide)]
    rw [hstep_ne 11 12 #[] .JUMPI (by decide) (by decide) (by decide)]
    rw [hstep_ne 12 13 #[] .PUSH0 (by decide) (by decide) (by decide)]
    rw [hstep_ne 13 14 #[] .PUSH0 (by decide) (by decide) (by decide)]
    rw [hstep_ne 14 15 #[] .REVERT (by decide) (by decide) (by decide)]
    rw [hstep_jd 15 #[] (by decide)]
    change D_J_aux verifyAccountCode 16 #[UInt256.ofNat 15] = #[UInt256.ofNat 15]
    rw [hstep_ne 16 18 #[UInt256.ofNat 15] (.Push .PUSH1) (by decide) (by decide) (by decide)]
    rw [hstep_ne 18 19 #[UInt256.ofNat 15] .PUSH0 (by decide) (by decide) (by decide)]
    rw [hstep_ne 19 20 #[UInt256.ofNat 15] .PUSH0 (by decide) (by decide) (by decide)]
    rw [hstep_ne 20 21 #[UInt256.ofNat 15] .APPROVE (by decide) (by decide) (by decide)]
    rw [hdone 21 #[UInt256.ofNat 15] (by decide)]
  rw [hdj]
  simp [Array.contains]

/-- **VerifyAccount (claim present):**
    When `trustedVerifier` has attested to `(key, ftx.sigHash)` in a Hegota non-proof frame
    targeting `ftx.sender` with execution approval enabled, `verifyAccountCode` either runs
    out of gas or succeeds with unchanged `σ`, empty output, `senderApproved = true`, and
    unchanged `stateGasLeft`. -/
theorem verifyAccount_approves_of_claim
    {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {ftx : FrameTxContext} {frame : FrameInfo}
    (hcode : I.code = verifyAccountCode)
    (hfork : I.header.fork.hasHegota = true)
    (hftx : I.frameTx = some ftx)
    (hframe : ftx.currentFrame? = some frame)
    (hnotproof : frame.mode ≠ .proof)
    (htarget : I.codeOwner = frame.resolvedTarget)
    (hsender : frame.resolvedTarget = ftx.sender)
    (hallowed : approveScopeAllowed frame.flags APPROVE_EXECUTION)
    (hnotapp : A.approval.senderApproved = false)
    (hclaim : ftx.hasClaim trustedVerifierWord
        (uInt256OfByteArray (I.calldata.readBytes 0 32)) ftx.sigHash = some ⟨1⟩) :
    Ξ σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (A' : Substate),
        Ξ σ σ₀ g.toUInt256 A I = .ok (.success (σ, g', A') ByteArray.empty) ∧
        A'.approval = { A.approval with senderApproved := true } ∧
        A'.stateGasLeft = A.stateGasLeft := by
  have htx : ftx.txParam I.blobVersionedHashes.length A.stateGasLeft (UInt256.ofNat 0x08) =
      some ftx.sigHash :=
    txParam_sigHash hframe hnotproof
  have r0 := RDFrame.initState (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  have r1 := r0.push1 (UInt256.ofNat 0x08) (by decide) (by evm_ov)
  have r2 := r1.txparam hfork hftx htx (by decide) (by evm_ov)
  have r3 := r2.push0 (by decide) (by evm_ov)
  have r4 := r3.calldataload (by decide) (by evm_ov)
  have r5 := r4.push2 trustedVerifierWord (by decide) (by evm_ov)
  have r6 := r5.hasclaim hfork hftx hclaim (by decide) (by evm_ov)
  have r7 := r6.push1 (UInt256.ofNat 15) (by decide) (by evm_ov)
  have r8 := r7.jumpi_taken (by decide) (by decide) verifyAccount_DJ (by evm_ov)
  have r9 := r8.jumpdest (by decide) (by evm_ov)
  have r10 := r9.push1 APPROVE_EXECUTION (by decide) (by evm_ov)
  have r11 := r10.push0 (by decide) (by evm_ov)
  have r12 := r11.push0 (by decide) (by evm_ov)
  have rApp := r12.approveExec hfork hftx hframe hnotproof (by decide) htarget hallowed hnotapp
    hsender (by evm_ov)
  rw [show (⟨0⟩ : UInt256).toNat = 0 from rfl, byteArray_readWithPadding_zero] at rApp
  exact RDapproveXi hcode rApp

/-- **VerifyAccount (claim absent):**
    Composes the automatically generated `Blocks.verifyAccount_block_0_fallthrough` and
    `Blocks.verifyAccount_block_12` summaries to prove that when the claim is missing,
    `verifyAccountCode` either runs out of gas or reverts. -/
theorem verifyAccount_reverts_of_no_claim
    {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {ftx : FrameTxContext} {frame : FrameInfo}
    (hcode : I.code = verifyAccountCode)
    (hfork : I.header.fork.hasHegota = true)
    (hftx : I.frameTx = some ftx)
    (hframe : ftx.currentFrame? = some frame)
    (hnotproof : frame.mode ≠ .proof)
    (hnoclaim : ftx.hasClaim trustedVerifierWord
        (uInt256OfByteArray (I.calldata.readBytes 0 32)) ftx.sigHash = some ⟨0⟩) :
    Ξ σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (o : ByteArray),
        Ξ σ σ₀ g.toUInt256 A I = .ok (.revert g' o) := by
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
  have r0 := RD.initState (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  have r12 := verifyAccount_block_0_fallthrough (by decide) hfork
    (by simp [htx]) hhcIsSome hhcZero r0
  have rRev := verifyAccount_block_12 (by decide) r12
  exact RDrevXi hcode rRev

/-- **VerifyAccount (wrong `codeOwner`, e.g. invoked via `CALL`):**
    Even when the claim is valid, composing the generated `Blocks.verifyAccount_block_0_taken`
    and `Blocks.verifyAccount_block_15` summaries with `RD.approveRevertStatic` proves that
    `APPROVE` reverts whenever `I.codeOwner ≠ frame.resolvedTarget`. -/
theorem verifyAccount_reverts_of_wrong_codeOwner
    {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {ftx : FrameTxContext} {frame : FrameInfo}
    (hcode : I.code = verifyAccountCode)
    (hfork : I.header.fork.hasHegota = true)
    (hftx : I.frameTx = some ftx)
    (hframe : ftx.currentFrame? = some frame)
    (hnotproof : frame.mode ≠ .proof)
    (hwrong : I.codeOwner ≠ frame.resolvedTarget)
    (hclaim : ftx.hasClaim trustedVerifierWord
        (uInt256OfByteArray (I.calldata.readBytes 0 32)) ftx.sigHash = some ⟨1⟩) :
    Ξ σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (o : ByteArray),
        Ξ σ σ₀ g.toUInt256 A I = .ok (.revert g' o) := by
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
  have r0 := RD.initState (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  have r15 := verifyAccount_block_0_taken (by decide) hfork
    (by simp [htx]) hhcIsSome hhcNeZero verifyAccount_DJ r0
  have r20 := verifyAccount_block_15 (by decide) r15
  have rRev := r20.approveRevertStatic hfork hftx hframe hnotproof (by decide) (Or.inl hwrong) (by decide)
  exact RDrevXi hcode rRev

/-- **Delegatee implementation (`approveExecImplCode`):**
    Executes `PUSH1 0x02; PUSH0; PUSH0; APPROVE` and either runs out of gas or succeeds
    with unchanged `σ`, `senderApproved = true`, unchanged `stateGasLeft`, and empty output. -/
theorem approveExecImpl_approves
    {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {ftx : FrameTxContext} {frame : FrameInfo}
    (hcode : I.code = approveExecImplCode)
    (hfork : I.header.fork.hasHegota = true)
    (hftx : I.frameTx = some ftx)
    (hframe : ftx.currentFrame? = some frame)
    (hnotproof : frame.mode ≠ .proof)
    (htarget : I.codeOwner = frame.resolvedTarget)
    (hsender : frame.resolvedTarget = ftx.sender)
    (hallowed : approveScopeAllowed frame.flags APPROVE_EXECUTION)
    (hnotapp : A.approval.senderApproved = false) :
    Ξ σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (A' : Substate),
        Ξ σ σ₀ g.toUInt256 A I = .ok (.success (σ, g', A') ByteArray.empty) ∧
        A'.approval = { A.approval with senderApproved := true } ∧
        A'.stateGasLeft = A.stateGasLeft := by
  have r0 := RDFrame.initState (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  have r1 := r0.push1 APPROVE_EXECUTION (by decide) (by evm_ov)
  have r2 := r1.push0 (by decide) (by evm_ov)
  have r3 := r2.push0 (by decide) (by evm_ov)
  have rApp := r3.approveExec hfork hftx hframe hnotproof (by decide) htarget hallowed hnotapp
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
    {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {ftx : FrameTxContext} {frame : FrameInfo}
    (hcode : I.code = delegateProxyCode)
    (hfork : I.header.fork.hasHegota = true)
    (hftx : I.frameTx = some ftx)
    (hframe : ftx.currentFrame? = some frame)
    (hnotproof : frame.mode ≠ .proof)
    (htarget : I.codeOwner = frame.resolvedTarget)
    (hsender : frame.resolvedTarget = ftx.sender)
    (hallowed : approveScopeAllowed frame.flags APPROVE_EXECUTION)
    (hnotapp : A.approval.senderApproved = false)
    (hdepth : I.depth.val < 1024)
    (himpl : toExecute I.header.fork σ approveImplAddr = .Code approveExecImplCode) :
    Ξ σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (A' : Substate),
        Ξ σ σ₀ g.toUInt256 A I = .ok (.success (σ, g', A') ByteArray.empty) ∧
        (A'.approval = { A.approval with senderApproved := true } ∨ A'.approval = A.approval) ∧
        A'.stateGasLeft = A.stateGasLeft := by
  have r0 := RDFrame.initState (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  have r1 := r0.push0 (by decide) (by evm_ov)
  have r2 := r1.push0 (by decide) (by evm_ov)
  have r3 := r2.push0 (by decide) (by evm_ov)
  have r4 := r3.push0 (by decide) (by evm_ov)
  have r5 := r4.push2 (UInt256.ofNat 0x4444) (by decide) (by evm_ov)
  have r6 := r5.push2 (UInt256.ofNat 50000) (by decide) (by evm_ov)
  obtain ⟨σ', z, o, A_in, A_sub, callGas, g'', k', C', hAinApp, hAinSg, hΘ, r7⟩ :=
    r6.delegatecall (by decide) hdepth (by evm_ov)
  have r8 := r7.pop (by decide) (by evm_ov)
  have rStop := r8.stop (by decide) (by evm_ov)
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
        Θ σ (initState σ σ₀ g A I).σ₀ A_in I.source I.sender I.codeOwner
          (.Code approveExecImplCode) callGas (UInt256.ofNat I.gasPrice) ⟨0⟩ I.weiValue
          (ByteArray.empty.readWithPadding (⟨0⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat)
          (I.depth + 1) I.header I.blobVersionedHashes I.blocks I.perm I.frameTx =
        (let result : AccountMap × UInt256 × Substate × ByteArray :=
          match Ξ σ (initState σ σ₀ g A I).σ₀ callGas A_in I_inner with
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
          match Ξ x (initState σ σ₀ g A I).σ₀ callGas A_in I_inner with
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
      (σ := σ) (σ₀ := (initState σ σ₀ g A I).σ₀) (A := A_in) (I := I_inner)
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
      · simp only [ite_eq_right hempty] at hΘ'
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

end Proofs.HegotaVerifyAccount
