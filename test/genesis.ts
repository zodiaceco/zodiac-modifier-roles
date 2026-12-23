/**
 * The contracts every test chain starts with, at their mainnet addresses.
 * `genesis.json` holds their code: after changing this list, rebuild it with
 * `bun run build:genesis <network | rpc url>`.
 */
import type { Address, Hash, Hex } from "viem";

type Predeploy = {
  address: Address;
  /** Hash of the runtime code. For Safe's, as in `@safe-global/safe-deployments`. */
  codeHash: Hash;
  /** What the constructor stored, by slot. */
  storage?: Record<Hex, Hex>;
};

/** The constructor sets `threshold` to 1, so that nobody can set up the singleton. */
const singletonStorage = { "0x4": "0x1" } as const;

export const SAFES = {
  "1.3.0": {
    singleton: {
      address: "0x69f4D1788e39c87893C980c06EdF4b7f686e2938",
      codeHash:
        "0xbba688fbdb21ad2bb58bc320638b43d94e7d100f6f3ebaab0a4e4de6304b1c2e",
      storage: singletonStorage,
    },
    proxyFactory: {
      address: "0xC22834581EbC8527d974F8a1c97E1bEA4EF910BC",
      codeHash:
        "0x337d7f54be11b6ed55fef7b667ea5488db53db8320a05d1146aa4bd169a39a9b",
    },
    fallbackHandler: {
      address: "0x017062a1dE2FE6b99BE3d9d37841FeD19F573804",
      codeHash:
        "0x03e69f7ce809e81687c69b19a7d7cca45b6d551ffdec73d9bb87178476de1abf",
    },
  },
  "1.4.1": {
    singleton: {
      address: "0x41675C099F32341bf84BFc5382aF534df5C7461a",
      codeHash:
        "0x1fe2df852ba3299d6534ef416eefa406e56ced995bca886ab7a553e6d0c5e1c4",
      storage: singletonStorage,
    },
    proxyFactory: {
      address: "0x4e1DCf7AD4e460CfD30791CCC4F9c8a4f820ec67",
      codeHash:
        "0x50c3cdc4074750a7a974204a716c999edd37482f907608d960b2b025ee0b3317",
    },
    fallbackHandler: {
      address: "0xfd0732Dc9E303f09fCEf3a7388Ad10A83459Ec99",
      codeHash:
        "0x7c6007a5d711cea8dfd5d91f5940ec29c7f200fe511eb1fc1397b367af3c42f9",
    },
  },
  "1.5.0": {
    singleton: {
      address: "0xFf51A5898e281Db6DfC7855790607438dF2ca44b",
      codeHash:
        "0xdda019cbd7c867a533a2a86e5c53434fdc50b13122b5a5ddb4a8df61b31c20f2",
      storage: singletonStorage,
    },
    proxyFactory: {
      address: "0x14F2982D601c9458F93bd70B218933A6f8165e7b",
      codeHash:
        "0x967dae4cda22b0c9ef7f31b010bdc1ceb0af9904b0c3dc060b5302e4c18a4529",
    },
    fallbackHandler: {
      address: "0x3EfCBb83A4A7AfcB4F68D501E2c2203a38be77f4",
      codeHash:
        "0x3c6a85bcf7b563daa624b884b4e9a1b9fa5371edde7be945d998071a48f28bbc",
    },
  },
} as const satisfies Record<string, Record<string, Predeploy>>;

/** Safe's MultiSend 1.4.1. */
export const MULTI_SEND = {
  address: "0x38869bf66a61cF6bDB996A6aE40D5853Fd43B526",
  codeHash:
    "0x0e4f7fc66550a322d1e7688e181b75e217e662a4f3f4d6a29b22bc61217c4b77",
} as const satisfies Predeploy;

/** What `deployMastercopy` and `deployProxy` of core-contracts deploy with. */
const ZODIAC_FACTORIES: Predeploy[] = [
  // ERC-2470 singleton factory
  {
    address: "0xce0042B868300000d44A59004Da54A005ffdcf9f",
    codeHash:
      "0xc4d5542b53a8b779595a20a8ddd60e58a6c49d3c3decc2df83ced1c69c8ca807",
  },
  // ModuleProxyFactory
  {
    address: "0x000000000000aDdB49795b0f9bA5BC298cDda236",
    codeHash:
      "0x01623cbcf010a1c326230f1b2d5f48a66b440232ee49096102bc84967dc5f21e",
  },
];

export const PREDEPLOYS: Predeploy[] = [
  ...ZODIAC_FACTORIES,
  MULTI_SEND,
  ...Object.values(SAFES).flatMap((contracts) => Object.values(contracts)),
];
