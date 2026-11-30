# Smart contracts

## Development

Requires Node 24 and [anvil](https://getfoundry.sh) (`foundryup`).

```bash
yarn build         # Compile contracts with solc-js into build/
yarn test          # Run tests, each file on its own anvil chain
yarn check:types   # Typecheck scripts and tests
```

Contracts compile with solc-js (`scripts/compile.ts`), which writes typed
artifacts for the tests (`build/contracts.ts`), the ABIs the package exports
(`build/abis.js`) and the compiler input and output the mastercopy scripts use
(`build/build-info.json`).

### Mastercopies

```bash
yarn deploy:mastercopy <network | rpc url>
yarn verify:mastercopy <network | rpc url>
```

Networks: arbitrum, base, gnosis, mainnet, optimism, sepolia (see
`scripts/network.ts`). The deployer is `PK`, or else the first account of
`MNEMONIC`; mainnet and sepolia need `INFURA_KEY`, and verification needs
`ETHERSCAN_API_KEY`. They are read from the environment or `.env`.

## Concepts

### PermissionChecker

#### Allowance Tracing

As the permission checker traverses down the condition config tree, it keeps a record of all parameter config nodes that utilize allowances. If the overall check is successful, this trace is utilized to track and update all allowances used by the call.
