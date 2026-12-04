# Smart contracts

## Development

Requires [Bun](https://bun.sh) and [anvil](https://getfoundry.sh) (`foundryup`).

```bash
bun run build         # Compile contracts with solc-js into build/
bun run test          # Run tests in parallel, each file on its own anvil chain
bun run check:types   # Typecheck scripts and tests
```

Contracts compile with solc-js (`scripts/compile.ts`), which writes typed
artifacts for the tests (`build/contracts.ts`), the ABIs the package exports
(`build/abis.js`) and the compiler input and output the mastercopy scripts use
(`build/build-info.json`).

### Mastercopies

```bash
bun run deploy:mastercopy <network | rpc url>
bun run verify:mastercopy <network | rpc url>
```

Networks: arbitrum, base, gnosis, mainnet, optimism, sepolia (see
`scripts/network.ts`). The deployer is `PK`, or else the first account of
`MNEMONIC`; mainnet and sepolia need `INFURA_KEY`, and verification needs
`ETHERSCAN_API_KEY`. They are read from the environment or `.env`, which Bun loads.

## Concepts

### PermissionChecker

#### Allowance Tracing

As the permission checker traverses down the condition config tree, it keeps a record of all parameter config nodes that utilize allowances. If the overall check is successful, this trace is utilized to track and update all allowances used by the call.
