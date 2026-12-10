import Ethereum.State.Account
import Ethereum.UInt256

/-!
# Hegota Example Contract Bytecodes

Minimal EIP-8141 (`TXPARAM`, `HASCLAIM`, `APPROVE`) and `DELEGATECALL` → `APPROVE`
contracts used to exercise and verify `EVMLean`/`EquiVM`'s Hegota single-frame
semantics end to end.
-/

namespace Proofs.HegotaVerifyAccount

open Ethereum

/-- Trusted verifier address hardcoded in `verifyAccountCode` (`0x0000...abcd`). -/
def trustedVerifierWord : UInt256 := UInt256.ofNat 0xabcd

/-- Minimal EIP-8141 `VERIFY` frame smart account (21 bytes):
    ```
    pc  0: 60 08       PUSH1 0x08      -- TXPARAM selector: sigHash
    pc  2: b0          TXPARAM         -- [sigHash]
    pc  3: 5f          PUSH0           -- [0, sigHash]
    pc  4: 35          CALLDATALOAD    -- [key, sigHash]
    pc  5: 61 ab cd    PUSH2 0xabcd    -- [trustedVerifier, key, sigHash]
    pc  8: b4          HASCLAIM        -- [hasClaim]
    pc  9: 60 0f       PUSH1 15        -- [15, hasClaim]
    pc 11: 57          JUMPI           -- jump to pc 15 if hasClaim ≠ 0
    pc 12: 5f          PUSH0           -- [0]
    pc 13: 5f          PUSH0           -- [0, 0]
    pc 14: fd          REVERT          -- reject when claim is absent
    pc 15: 5b          JUMPDEST        -- []
    pc 16: 60 02       PUSH1 0x02      -- APPROVE_EXECUTION
    pc 18: 5f          PUSH0           -- [0, 0x02]
    pc 19: 5f          PUSH0           -- [0, 0, 0x02]
    pc 20: aa          APPROVE         -- approve execution with empty output
    ```
-/
def verifyAccountCode : ByteArray :=
  ByteArray.mk #[
    0x60, 0x08,
    0xb0,
    0x5f,
    0x35,
    0x61, 0xab, 0xcd,
    0xb4,
    0x60, 0x0f,
    0x57,
    0x5f,
    0x5f,
    0xfd,
    0x5b,
    0x60, 0x02,
    0x5f,
    0x5f,
    0xaa
  ]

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

end Proofs.HegotaVerifyAccount
