import Reasoning.Reach
import Proofs.HegotaVerifyAccount.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace Proofs.HegotaVerifyAccount.Blocks

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem verifyAccount_block_0_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hhegota : fork ≥ .hegota)
    (htxparam0 : (txParamOpt ee 0 (UInt256.ofNat 8)).isSome = true)
    (hhasclaim0 : (hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).isSome = true)
    (hcond : ((hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).getD (⟨0⟩ : UInt256)) ≠ (UInt256.ofNat 0))
    (h : RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 15) R mem aw rdata σ (k + 8) (C + ((29))) := by
  let r0 := h
  have d0 := Proofs.HegotaVerifyAccount.Bytecode.decodes_code (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 8) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.txparam hhegota (by decide) htxparam0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 43981) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.hasclaim hhegota hhasclaim0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 15) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.jumpiT d7.head hcond (Proofs.HegotaVerifyAccount.Bytecode.jumpdest_code (t := 15) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem verifyAccount_block_0_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hhegota : fork ≥ .hegota)
    (htxparam0 : (txParamOpt ee 0 (UInt256.ofNat 8)).isSome = true)
    (hhasclaim0 : (hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).isSome = true)
    (hcond : ((hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).getD (⟨0⟩ : UInt256)) ≠ (UInt256.ofNat 0))
    (h : RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 15) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (verifyAccount_block_0_taken hstack hhegota htxparam0 hhasclaim0 hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem verifyAccount_block_0_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hhegota : fork ≥ .hegota)
    (htxparam0 : (txParamOpt ee 0 (UInt256.ofNat 8)).isSome = true)
    (hhasclaim0 : (hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).isSome = true)
    (hcond : ((hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).getD (⟨0⟩ : UInt256)) = (UInt256.ofNat 0))
    (h : RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 12) R mem aw rdata σ (k + 8) (C + ((29))) := by
  let r0 := h
  have d0 := Proofs.HegotaVerifyAccount.Bytecode.decodes_code (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 8) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.txparam hhegota (by decide) htxparam0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 43981) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.hasclaim hhegota hhasclaim0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 15) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem verifyAccount_block_0_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hhegota : fork ≥ .hegota)
    (htxparam0 : (txParamOpt ee 0 (UInt256.ofNat 8)).isSome = true)
    (hhasclaim0 : (hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).isSome = true)
    (hcond : ((hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).getD (⟨0⟩ : UInt256)) = (UInt256.ofNat 0))
    (h : RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 12) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (verifyAccount_block_0_fallthrough hstack hhegota htxparam0 hhasclaim0 hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 12. -/
theorem verifyAccount_block_12 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 12) R mem aw rdata σ k C)
    : RDrev fork Proofs.HegotaVerifyAccount.verifyAccountBytecode g s0 := by
  let r0 := h
  have d0 := (Proofs.HegotaVerifyAccount.Bytecode.decodes_code (t := 0) rfl).drop 8 12 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `verifyAccount_block_15`. -/
def verifyAccount_block_15_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: (⟨0⟩ : UInt256) :: (UInt256.ofNat 2) :: R)

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem verifyAccount_block_15 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 15) R mem aw rdata σ k C)
    : RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 20) (verifyAccount_block_15_stack (R := R)) mem aw rdata σ (k + 4) (C + ((8))) := by
  let r0 := h
  have d0 := Proofs.HegotaVerifyAccount.Bytecode.decodes_code (t := 15) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem verifyAccount_block_15_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 15) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Proofs.HegotaVerifyAccount.verifyAccountBytecode ee g s0 (UInt256.ofNat 20) (verifyAccount_block_15_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (verifyAccount_block_15 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 20: approve (0xaa). No RD transition is asserted. -/

end Proofs.HegotaVerifyAccount.Blocks
