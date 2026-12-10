import Reasoning.Reach
import Proofs.HegotaVerifyAccount.Bytecode

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace Proofs.HegotaVerifyAccount.Blocks

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem verifyAccount_block_0_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hfork_hegota : ee.header.fork.hasHegota = true)
    (htxparam0 : (txParamOpt ee 0 (UInt256.ofNat 8)).isSome = true)
    (hhasclaim0 : (hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).isSome = true)
    (hcond : ((hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).getD (⟨0⟩ : UInt256)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Proofs.HegotaVerifyAccount.verifyAccountCode 0).contains (UInt256.ofNat 15) = true)
    (h : RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 15) R mem aw rdata σ (k + 8) (C + ((29))) := by
  let r0 := h
  have r1 := r0.push1 (UInt256.ofNat 8) (by native_decide) (by evm_ov)
  have r2 := r1.txparam hfork_hegota (by decide) htxparam0 (by native_decide) (by evm_ov)
  have r3 := r2.push0 (by native_decide) (by evm_ov)
  have r4 := r3.calldataload (by native_decide) (by evm_ov)
  have r5 := r4.push2 (UInt256.ofNat 43981) (by native_decide) (by evm_ov)
  have r6 := r5.hasclaim hfork_hegota hhasclaim0 (by native_decide) (by evm_ov)
  have r7 := r6.push1 (UInt256.ofNat 15) (by native_decide) (by evm_ov)
  have r8 := r7.jumpiT (by native_decide) hcond hvalid (by evm_ov)
  have rFinal := RD.normalizePC (pc' := (UInt256.ofNat 15)) r8 (by native_decide)
  exact RD.normalizeCounters rFinal (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem verifyAccount_block_0_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hfork_hegota : ee.header.fork.hasHegota = true)
    (htxparam0 : (txParamOpt ee 0 (UInt256.ofNat 8)).isSome = true)
    (hhasclaim0 : (hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).isSome = true)
    (hcond : ((hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).getD (⟨0⟩ : UInt256)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Proofs.HegotaVerifyAccount.verifyAccountCode 0).contains (UInt256.ofNat 15) = true)
    (h : RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 15) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (verifyAccount_block_0_taken hstack hfork_hegota htxparam0 hhasclaim0 hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem verifyAccount_block_0_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hfork_hegota : ee.header.fork.hasHegota = true)
    (htxparam0 : (txParamOpt ee 0 (UInt256.ofNat 8)).isSome = true)
    (hhasclaim0 : (hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).isSome = true)
    (hcond : ((hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).getD (⟨0⟩ : UInt256)) = (UInt256.ofNat 0))
    (h : RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 12) R mem aw rdata σ (k + 8) (C + ((29))) := by
  let r0 := h
  have r1 := r0.push1 (UInt256.ofNat 8) (by native_decide) (by evm_ov)
  have r2 := r1.txparam hfork_hegota (by decide) htxparam0 (by native_decide) (by evm_ov)
  have r3 := r2.push0 (by native_decide) (by evm_ov)
  have r4 := r3.calldataload (by native_decide) (by evm_ov)
  have r5 := r4.push2 (UInt256.ofNat 43981) (by native_decide) (by evm_ov)
  have r6 := r5.hasclaim hfork_hegota hhasclaim0 (by native_decide) (by evm_ov)
  have r7 := r6.push1 (UInt256.ofNat 15) (by native_decide) (by evm_ov)
  have r8 := r7.jumpiNT (by native_decide) hcond (by evm_ov)
  have rFinal := RD.normalizePC (pc' := (UInt256.ofNat 12)) r8 (by native_decide)
  exact RD.normalizeCounters rFinal (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem verifyAccount_block_0_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hfork_hegota : ee.header.fork.hasHegota = true)
    (htxparam0 : (txParamOpt ee 0 (UInt256.ofNat 8)).isSome = true)
    (hhasclaim0 : (hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).isSome = true)
    (hcond : ((hasClaimOpt ee (UInt256.ofNat 43981) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) ((txParamOpt ee 0 (UInt256.ofNat 8)).getD (⟨0⟩ : UInt256))).getD (⟨0⟩ : UInt256)) = (UInt256.ofNat 0))
    (h : RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 12) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (verifyAccount_block_0_fallthrough hstack hfork_hegota htxparam0 hhasclaim0 hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 12. -/
theorem verifyAccount_block_12 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 12) R mem aw rdata σ k C)
    : RDrev Proofs.HegotaVerifyAccount.verifyAccountCode g s0 := by
  let r0 := h
  have r1 := r0.push0 (by native_decide) (by evm_ov)
  have r2 := r1.push0 (by native_decide) (by evm_ov)
  exact RD.genRev r2 (by native_decide) (by evm_ov)

/-- Final stack for bytecode block summary `verifyAccount_block_15`. -/
def verifyAccount_block_15_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: (⟨0⟩ : UInt256) :: (UInt256.ofNat 2) :: R)

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem verifyAccount_block_15 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 15) R mem aw rdata σ k C)
    : RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 20) (verifyAccount_block_15_stack (R := R)) mem aw rdata σ (k + 4) (C + ((8))) := by
  let r0 := h
  have r1 := r0.jumpdest (by native_decide) (by evm_ov)
  have r2 := r1.push1 (UInt256.ofNat 2) (by native_decide) (by evm_ov)
  have r3 := r2.push0 (by native_decide) (by evm_ov)
  have r4 := r3.push0 (by native_decide) (by evm_ov)
  have rFinal := RD.normalizePC (pc' := (UInt256.ofNat 20)) r4 (by native_decide)
  exact RD.normalizeCounters rFinal (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem verifyAccount_block_15_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 15) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD Proofs.HegotaVerifyAccount.verifyAccountCode ee g s0 (UInt256.ofNat 20) (verifyAccount_block_15_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (verifyAccount_block_15 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 20: approve (0xaa). No RD transition is asserted. -/

end Proofs.HegotaVerifyAccount.Blocks
