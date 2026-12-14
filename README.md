> [!IMPORTANT]
> **This repository hosts Roles v3, which is not yet released for production.** The contracts and the docs here may change in breaking ways.
>
> **Roles v2**, the version in production today, and its tooling (including the `zodiac-roles-sdk` 4.x releases on npm) live at **[zodiaceco/zodiac-modifier-roles-v2](https://github.com/zodiaceco/zodiac-modifier-roles-v2)**.

---

# Zodiac Roles Modifier v3

[![Build Status](https://github.com/zodiaceco/zodiac-modifier-roles/actions/workflows/ci.yml/badge.svg)](https://github.com/zodiaceco/zodiac-modifier-roles/actions/workflows/ci.yml)
[![Contributor Covenant](https://img.shields.io/badge/Contributor%20Covenant-2.1-4baaaa.svg)](https://github.com/gnosisguild/CODE_OF_CONDUCT)

The Roles Modifier belongs to the [Zodiac](https://github.com/gnosisguild/zodiac) collection of tools, which can be accessed through the Zodiac App available on [Safe](https://safe.global/).

If you have any questions about Zodiac, join the [Gnosis Guild Discord](http://discord.gnosisguild.org). Follow [@GnosisGuild](https://twitter.com/gnosisguild) on Twitter for updates.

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

### Deployments

Roles v3 is not yet deployed for production. The first release targets Ethereum, Optimism, Gnosis, Arbitrum, Base and Sepolia; Zodiac deploys it to further chains.

The production **Roles v2** contracts, their addresses and the chains they are deployed on are listed at [zodiaceco/zodiac-modifier-roles-v2](https://github.com/zodiaceco/zodiac-modifier-roles-v2#deployments).

### SDK

`@zodiaceco/roles-core` exports the contract ABIs, and the functions that
check and pack conditions on the client. Packing on the client is the
cheapest way to apply a permission: the contract stores the bytes as they
are, without checking them.

```ts
import { checkAndPack, isValidPacked, unpack } from "@zodiaceco/roles-core";

const packed = checkAndPack(condition); // throws InvalidConditionError
isValidPacked(packed); // true for exactly the bytes checkAndPack can return
unpack(packed); // the condition again
```

`checkAndPack` enforces the rules of [Condition tree
integrity](specs/integrity.md) and returns the same bytes as
`Evaluator.pack`. A condition is the flat, breadth-first form the contract
takes (`Condition` in `src/types.ts`). When reading stored permissions, use
`isValidPacked` to report conditions that did not come from `checkAndPack`;
empty bytes mean no condition.

### Development

Requires [Bun](https://bun.sh) and [anvil](https://getfoundry.sh) (`foundryup`).

```bash
bun install
bun run build         # Compile contracts with solc-js into build/, the SDK into dist/
bun run test          # Run tests in parallel, each file on its own anvil chain
bun run check:types   # Typecheck scripts and tests
```

Contracts compile with solc-js (`scripts/compile.ts`), which writes typed
artifacts for the tests (`build/contracts.ts`), the ABIs the package exports
(`build/abis.js`) and the compiler input and output the mastercopy scripts use
(`build/build-info.json`).

#### Formal verification

`formal/` holds machine-checked proofs (Lean 4) of the evaluator, the Core,
the SDK's packing and the signing library: what is proven, what is tested and what is not
covered is in [formal/README.md](formal/README.md). The differential tests in
`test/formal/` compare the Lean models with the contracts and the SDK; they skip unless
the Lean drivers are built (`cd formal && lake build`, Lean via
[elan](https://github.com/leanprover/elan)).

#### Mastercopies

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

#### SDK

The TypeScript SDK in `src/` is licensed under **LGPL-3.0-only**.

---

#### Summary

| Component Type | License Now   | License After 2030-03-01 |
| -------------- | ------------- | ------------------------ |
| Contracts      | BUSL-1.1      | LGPL-3.0-or-later        |
| SDK (`src/`)   | LGPL-3.0-only | LGPL-3.0-only            |
