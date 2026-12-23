> [!IMPORTANT]
> **This repository hosts Roles v3, which is not yet released for production.** The contracts and the docs here may change in breaking ways.
>
> **Roles v2**, the version in production today, and its tooling (including the `zodiac-roles-sdk` 4.x releases on npm) live at **[zodiaceco/zodiac-modifier-roles-v2](https://github.com/zodiaceco/zodiac-modifier-roles-v2)**.

---

# Zodiac Roles Modifier v3

[![Build Status](https://github.com/zodiaceco/zodiac-modifier-roles/actions/workflows/ci.yml/badge.svg)](https://github.com/zodiaceco/zodiac-modifier-roles/actions/workflows/ci.yml)
[![Contributor Covenant](https://img.shields.io/badge/Contributor%20Covenant-2.1-4baaaa.svg)](https://github.com/gnosisguild/CODE_OF_CONDUCT)

The Roles Modifier belongs to the [Zodiac](https://github.com/gnosisguild/zodiac) collection of tools, which can be accessed through the Zodiac App available on [Safe](https://safe.global/).

If you have any questions about Zodiac, join the [Gnosis Guild Discord](http://discord.gnosisguild.org). Follow [@zodiaceco](https://x.com/zodiaceco) on X for updates.

### About the Roles Modifier

This modifier allows avatars to enforce granular, role-based, permissions for attached modules.

Modules that have been granted a role are able to unilaterally make calls to any approved addresses, approved functions, and using approved parameters.

The interface mirrors the relevant parts of the Safe's interface, so this contract can be placed between Safe modules and the Safe itself to enforce role-based permissions.

The contracts have been developed with [Solidity 0.8.39](https://github.com/ethereum/solidity/releases/tag/v0.8.39) targeting evm version cancun.

### Features

- Create multiple roles
- Assign roles to addresses
- Allow roles access to call, delegate call, and/or send to address
- Scope which functions a role can call on given address
- Define conditions on function parameters

### Flow

- Define a role by setting targets, functions, and parameters that it can call
- Assign the role to an address with `assignRoles()`
- Address can now trigger the safe to call those targets, functions, and parameters via `execTransactionWithRole()`

### Signed transactions

Anyone can relay `execTransactionWithRoleSigned(tx, signature)` for an enabled EOA or ERC-1271 module. The EIP-712 domain uses the chain ID and the Roles instance as `verifyingContract`. Roles signs the chosen `roleKey` alongside Core's common transaction and authorization fields.

```text
RoleTx(address to,uint256 value,bytes data,uint8 operation,bytes32 roleKey,address module,bytes32 salt,uint64 deadline)
```

Roles checks permissions for `tx.module` under `tx.roleKey` at execution time. Execution is allowed through the signed Unix timestamp in seconds, inclusive. Use the largest `uint64` for no expiry. Only successful execution and settlement consume the digest. The module can revoke an unused signature with `invalidate(digest)`.

### Permission resolution

For each call, Roles uses the first configured entry in this order.

| Priority | Scope                       | Set or replace          | Remove                  |
| -------- | --------------------------- | ----------------------- | ----------------------- |
| 1        | Selector on a target        | `allowFunction`         | `clearFunction`         |
| 2        | Default for a target        | `allowTarget`           | `clearTarget`           |
| 3        | Global fallback by selector | `allowFunctionGlobally` | `clearFunctionGlobally` |

Only the selected entry's execution options and condition apply. The call
reverts if either check fails or if no entry applies. Empty calldata uses
only the target default.

**Clearing an entry can widen access.** `clearFunction` removes a function's
restriction, falling back to any target or global permission; `clearTarget`
leaves function entries intact and exposes other selectors to global
permissions.

Global permissions never allow ETH or delegatecall, and exclude the zero
address, the Roles Modifier, its avatar, and its execution target.

### Deployments

Roles v3 is not yet deployed for production. The first release targets Ethereum, Optimism, Gnosis, Arbitrum, Base and Sepolia; Zodiac deploys it to further chains.

The production **Roles v2** contracts, their addresses and the chains they are deployed on are listed at [zodiaceco/zodiac-modifier-roles-v2](https://github.com/zodiaceco/zodiac-modifier-roles-v2#deployments).

### Development

Requires [Bun](https://bun.sh) 1.5.0 and [Anvil](https://getfoundry.sh) (`foundryup`).

```bash
bun install
bun run compile       # Compile Solidity into artifacts/
bun run build         # Compile Solidity and build the npm package in dist/
bun run test          # Run tests in parallel, each file on its own Anvil chain
bun run check:types   # Typecheck package sources, scripts and tests with Bun
bun run fmt:check     # Check formatting with Bun and Prettier's Solidity plugin
```

Both `bun run test` and `bun run check:types` build the package first.
Unchanged contracts reuse the cached Solidity outputs in `artifacts/`.
These include typed contracts for tests (`contracts.ts`), public ABIs
(`abis.js` and `abis.d.ts`) and deployment and verification data (`build-info.json`).
The npm package ships the JavaScript and declarations in `dist/`, including
the public ABIs, and the Solidity sources in `contracts/` excluding tests.

The package exports `Condition` as a pair of trees (`shape` and `rule`).
Use `capture()` to link a shape to the operands that read it. The TypeScript
functions `pack`, `unpack` and `checkIntegrity` currently throw when called.

#### Mastercopies

Deploy the Roles mastercopy without constructor arguments. Direct calls to
`setUp` on the mastercopy revert. Create each Roles instance through
`ModuleProxyFactory` with `setUp(abi.encode(owner, avatar, target, evaluator))`
as the initializer so the proxy is configured in the deployment transaction.

Copy `.env.sample` to `.env` and fill in your keys, then:

```bash
bun run deploy:mastercopy <network | rpc url>
bun run verify:mastercopy <network | rpc url>
```

Networks: arbitrum, base, gnosis, mainnet, optimism, sepolia (see
`scripts/network.ts`). The deployer is `PK`, or else the first account of
`MNEMONIC`; mainnet and sepolia need `INFURA_KEY`, and verification needs
`ETHERSCAN_API_KEY`. They are read from the environment or `.env`, which Bun loads.

### Docs

- [Roles v3 preview](https://docs.zodiac.eco/developers/roles/v3) in the Zodiac docs
- [Condition tree integrity](specs/integrity.md): the rules a condition tree must follow to be stored
- [Security](specs/security.md)

### Security and Liability

All contracts are WITHOUT ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.

### License

This repository is licensed as follows:

#### Contracts

All smart contracts in this repository are licensed under the **Business Source License 1.1 (BUSL-1.1)**.

- Production use is restricted until **March 1, 2030**.
- On that date, these components will automatically convert to **LGPL-3.0-or-later**.

See `LICENSE.md` for full terms.

---

#### Summary

| Component Type | License Now | License After 2030-03-01 |
| -------------- | ----------- | ------------------------ |
| Contracts      | BUSL-1.1    | LGPL-3.0-or-later        |
