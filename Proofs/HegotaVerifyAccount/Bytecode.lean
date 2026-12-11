import Reasoning.Disassembly.Facts

/-! `VerifyAccount`'s runtime bytecode and its disassembly, see
`Reasoning/Disassembly/Facts.lean`. The bytes are those of `runtime.hex`. -/

set_option maxRecDepth 100000 in
/-- The runtime bytecode. -/
def Proofs.HegotaVerifyAccount.verifyAccountBytecode : ByteArray := ⟨#[
  0x60, 0x08, 0xb0, 0x5f, 0x35, 0x61, 0xab, 0xcd, 0xb4, 0x60, 0x0f, 0x57, 0x5f, 0x5f, 0xfd, 0x5b,
  0x60, 0x02, 0x5f, 0x5f, 0xaa]⟩

namespace Proofs.HegotaVerifyAccount.Bytecode

open Ethereum Ethereum.EVM EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf verifyAccountBytecode [])

def bytes : List UInt8 := verifyAccountBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : verifyAccountBytecode = filled bytes (fun _ => ⟨0⟩) sections :=
  eq_filled (by decide +kernel) _

/-- A section found in the tree decodes at its offset. -/
theorem decodes_code {t : Nat} {s : List Instr} (h : tree.get? t = some s) :
    Decodes verifyAccountBytecode (fun _ => ⟨0⟩) (UInt256.ofNat t) s :=
  decodes_tree check code_eq h

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination. -/
theorem jumpdest_code {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (hjd : startsJD s = true) (ht : t < 2 ^ 256 := by decide) :
    (D_J verifyAccountBytecode 0).contains (UInt256.ofNat t) = true :=
  jumpdest_tree check code_eq h hjd ht

end Proofs.HegotaVerifyAccount.Bytecode
