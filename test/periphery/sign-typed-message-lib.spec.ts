import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import {
  concatHex,
  decodeAbiParameters,
  encodeAbiParameters,
  encodeFunctionData,
  encodePacked,
  hashMessage,
  hashTypedData,
  keccak256,
  maxUint256,
  numberToHex,
  parseAbi,
  slice,
  toBytes,
  toHex,
  zeroHash,
  type Hex,
} from "viem";

import { network } from "../network.ts";
import type { SafeVersion } from "../safe.ts";
import { createSetup } from "../setup.ts";
import { ExecutionOptions } from "../utils.ts";
import { Status } from "../evaluator/helpers.ts";
import {
  array,
  buffer,
  calldata,
  capture,
  Encoding,
  tuple,
  word,
} from "../evaluator/shape.ts";
import { and, eq, uint } from "../evaluator/rule.ts";

const connection = await network.create();
const { viem, networkHelpers } = connection;
const { loadFixture } = networkHelpers;
const { deploySafe, deployRolesMod, packCondition } = createSetup(connection);

const SAFE_MESSAGE_TYPEHASH = keccak256(toBytes("SafeMessage(bytes message)"));

type TypeNode = {
  parent: bigint;
  encoding: Encoding;
  typeHash: Hex;
};

const typedData = {
  domain: {
    name: "Test",
    chainId: 1n,
  },
  types: {
    Mail: [
      { name: "to", type: "address" },
      { name: "contents", type: "string" },
      { name: "ids", type: "uint256[]" },
    ],
  },
  primaryType: "Mail",
  message: {
    to: "0x0000000000000000000000000000000000000001",
    contents: "hello",
    ids: [1n, 2n],
  },
} as const;

const encodedDomain = encodeAbiParameters(
  [{ type: "string" }, { type: "uint256" }],
  [typedData.domain.name, typedData.domain.chainId],
);

const encodedMessage = encodeAbiParameters(
  [{ type: "address" }, { type: "string" }, { type: "uint256[]" }],
  [typedData.message.to, typedData.message.contents, typedData.message.ids],
);

const domainTypeHash = keccak256(
  toBytes("EIP712Domain(string name,uint256 chainId)"),
);
const mailTypeHash = keccak256(
  toBytes("Mail(address to,string contents,uint256[] ids)"),
);

const domainNodes: readonly TypeNode[] = [
  { parent: 0n, encoding: Encoding.Tuple, typeHash: domainTypeHash },
  { parent: 0n, encoding: Encoding.Buffer, typeHash: zeroHash },
  { parent: 0n, encoding: Encoding.Word, typeHash: zeroHash },
];

const typeNodes: readonly TypeNode[] = [
  { parent: 0n, encoding: Encoding.Tuple, typeHash: domainTypeHash },
  { parent: 1n, encoding: Encoding.Tuple, typeHash: mailTypeHash },
  { parent: 0n, encoding: Encoding.Buffer, typeHash: zeroHash },
  { parent: 0n, encoding: Encoding.Word, typeHash: zeroHash },
  { parent: 1n, encoding: Encoding.Word, typeHash: zeroHash },
  { parent: 1n, encoding: Encoding.Buffer, typeHash: zeroHash },
  { parent: 1n, encoding: Encoding.Array, typeHash: zeroHash },
  { parent: 6n, encoding: Encoding.Word, typeHash: zeroHash },
];

/** Builds a `TypeNodeFlat[]` with the standard Test domain at index 0 and `messageNodes` rooted at index 1. */
function withDefaultDomain(
  messageRootTypeHash: Hex,
  messageChildren: (rootIndex: bigint) => readonly TypeNode[],
): TypeNode[] {
  // Indices: 0 = domain root, 1 = message root, 2..3 = domain fields, 4+ = message subtree
  return [
    domainNodes[0],
    { parent: 1n, encoding: Encoding.Tuple, typeHash: messageRootTypeHash },
    { ...domainNodes[1], parent: 0n },
    { ...domainNodes[2], parent: 0n },
    ...messageChildren(1n),
  ];
}

const typedDigest = hashTypedData(typedData);

function expectedPreimage(domainSeparator: Hex, message: Hex): Hex {
  const structHash = keccak256(
    encodeAbiParameters(
      [{ type: "bytes32" }, { type: "bytes32" }],
      [SAFE_MESSAGE_TYPEHASH, keccak256(message)],
    ),
  );
  return encodePacked(
    ["bytes2", "bytes32", "bytes32"],
    ["0x1901", domainSeparator, structHash],
  );
}

const typedMessageArgs = [encodedDomain, encodedMessage, typeNodes] as const;

const ALIASED_SELECTOR = "0x11223344" as const;
const APPROVED = "0x1626ba7e";
const NOT_APPROVED = /Hash not approved/;

const isValidLegacySignatureAbi = parseAbi([
  "function isValidSignature(bytes message, bytes signature) view returns (bytes4)",
]);

const wordHex = (n: bigint) => numberToHex(n, { size: 32 });

/** Builds fallback calldata from an aliased selector, 3 head pointers, and arbitrary tail bytes. */
const rawFallbackCall = (
  p0: bigint,
  p1: bigint,
  p2: bigint,
  tail: Hex = "0x",
): Hex =>
  concatHex([ALIASED_SELECTOR, wordHex(p0), wordHex(p1), wordHex(p2), tail]);

describe("SignTypedMessageLib", () => {
  after(async () => {
    await connection.close();
  });

  async function setupSafe(version?: SafeVersion) {
    const publicClient = await viem.getPublicClient();
    const safe = await deploySafe(version);
    const lib = await viem.deployContract("SignTypedMessageLib");
    const domainSeparator = await publicClient.readContract({
      ...safe,
      functionName: "domainSeparator",
    });

    /** What the Safe gets back from delegatecalling the library. */
    const simulate = async (data: Hex) => {
      const { result } = await publicClient.simulateContract({
        ...safe,
        functionName: "simulate",
        args: [lib.address, data],
      });
      return result;
    };

    const sign = (data: Hex) => safe.exec(lib.address, data, { operation: 1 });

    /** ERC-1271 without a signature only passes for onchain approvals. */
    const isValidSignature = (digest: Hex) =>
      publicClient.readContract({
        ...safe,
        functionName: "isValidSignature",
        args: [digest, "0x"],
      });

    const assertApproves = async (data: Hex, digest: Hex) => {
      await assert.rejects(isValidSignature(digest), NOT_APPROVED);
      await viem.assertions.emitWithArgs(
        sign(data),
        { abi: lib.abi, address: safe.address },
        "SignMsg",
        [keccak256(expectedPreimage(domainSeparator, digest))],
      );
      assert.equal(await isValidSignature(digest), APPROVED);
      await assert.rejects(isValidSignature(keccak256(digest)), NOT_APPROVED);
    };

    return {
      publicClient,
      safe,
      lib,
      domainSeparator,
      simulate,
      sign,
      isValidSignature,
      assertApproves,
    };
  }

  describe("only delegatecall", () => {
    async function setupDirect() {
      const [caller] = await viem.getWalletClients();
      const lib = await viem.deployContract("SignTypedMessageLib");
      return { caller, lib };
    }

    it("reverts with OnlyDelegateCall when signMessage is called directly", async () => {
      const { lib } = await loadFixture(setupDirect);

      await viem.assertions.revertWithCustomError(
        lib.write.signMessage([keccak256("0xdeadbeef")]),
        lib,
        "OnlyDelegateCall",
      );
    });

    it("reverts with OnlyDelegateCall when personalSign is called directly", async () => {
      const { lib } = await loadFixture(setupDirect);

      await viem.assertions.revertWithCustomError(
        lib.write.personalSign([toHex("hello")]),
        lib,
        "OnlyDelegateCall",
      );
    });

    it("reverts with OnlyDelegateCall when signTypedMessage is called directly", async () => {
      const { lib } = await loadFixture(setupDirect);

      await viem.assertions.revertWithCustomError(
        lib.write.signTypedMessage(typedMessageArgs),
        lib,
        "OnlyDelegateCall",
      );
    });

    it("reverts with OnlyDelegateCall when fallback is called directly", async () => {
      const { caller, lib } = await loadFixture(setupDirect);
      const encoded = encodeFunctionData({
        abi: lib.abi,
        functionName: "signTypedMessage",
        args: typedMessageArgs,
      });
      const aliased = `${ALIASED_SELECTOR}${encoded.slice(10)}` as Hex;

      await viem.assertions.revertWithCustomError(
        caller.sendTransaction({ to: lib.address, data: aliased }),
        lib,
        "OnlyDelegateCall",
      );
    });
  });

  for (const version of ["1.3.0", "1.4.1", "1.5.0"] as const)
    describe(`on Safe ${version}`, () => {
      const setup = () => setupSafe(version);

      it("safeMessagePreimage builds the SafeMessage approval preimage", async () => {
        const { lib, domainSeparator, simulate } = await loadFixture(setup);
        const message = "0x1234abcd" as const;

        const result = await simulate(
          encodeFunctionData({
            abi: lib.abi,
            functionName: "safeMessagePreimage",
            args: [message],
          }),
        );
        const [preimage] = decodeAbiParameters([{ type: "bytes" }], result);

        assert.equal(preimage, expectedPreimage(domainSeparator, message));
      });

      it("safeTypedMessagePreimage hashes EIP-712 typed data into a SafeMessage preimage", async () => {
        const { lib, domainSeparator, simulate } = await loadFixture(setup);

        const result = await simulate(
          encodeFunctionData({
            abi: lib.abi,
            functionName: "safeTypedMessagePreimage",
            args: typedMessageArgs,
          }),
        );
        const [preimage] = decodeAbiParameters([{ type: "bytes" }], result);

        assert.equal(preimage, expectedPreimage(domainSeparator, typedDigest));
      });

      it("signMessage approves a digest", async () => {
        const { lib, assertApproves } = await loadFixture(setup);
        const digest = keccak256("0xdeadbeef");

        await assertApproves(
          encodeFunctionData({
            abi: lib.abi,
            functionName: "signMessage",
            args: [digest],
          }),
          digest,
        );
      });

      it(`signMessage approves arbitrary bytes, which the legacy isValidSignature ${version === "1.5.0" ? "no longer checks" : "accepts"}`, async () => {
        const { publicClient, safe, lib, domainSeparator, sign } =
          await loadFixture(setup);
        const message = "0xdeadbeef" as const;
        const msgHash = keccak256(expectedPreimage(domainSeparator, message));
        const isValidLegacySignature = () =>
          publicClient.readContract({
            address: safe.address,
            abi: isValidLegacySignatureAbi,
            functionName: "isValidSignature",
            args: [message, "0x"],
          });

        await assert.rejects(isValidLegacySignature());
        await viem.assertions.emitWithArgs(
          sign(
            encodeFunctionData({
              abi: lib.abi,
              functionName: "signMessage",
              args: [message],
            }),
          ),
          { abi: lib.abi, address: safe.address },
          "SignMsg",
          [msgHash],
        );

        if (version === "1.5.0") {
          assert.equal(
            await publicClient.readContract({
              ...safe,
              functionName: "signedMessages",
              args: [msgHash],
            }),
            1n,
          );
          await assert.rejects(isValidLegacySignature());
        } else {
          assert.equal(await isValidLegacySignature(), "0x20c13b0b");
        }
      });

      it("personalSign approves an EIP-191 message", async () => {
        const { lib, assertApproves } = await loadFixture(setup);
        const message = "hello safe";

        await assertApproves(
          encodeFunctionData({
            abi: lib.abi,
            functionName: "personalSign",
            args: [toHex(message)],
          }),
          hashMessage(message),
        );
      });

      it("signTypedMessage approves an EIP-712 typed message", async () => {
        const { lib, assertApproves } = await loadFixture(setup);

        await assertApproves(
          encodeFunctionData({
            abi: lib.abi,
            functionName: "signTypedMessage",
            args: typedMessageArgs,
          }),
          typedDigest,
        );
      });

      it("fallback dispatches aliased selectors to signTypedMessage", async () => {
        const { lib, assertApproves } = await loadFixture(setup);

        const encoded = encodeFunctionData({
          abi: lib.abi,
          functionName: "signTypedMessage",
          args: typedMessageArgs,
        });
        await assertApproves(
          `${ALIASED_SELECTOR}${encoded.slice(10)}` as Hex,
          typedDigest,
        );
      });
    });

  describe("personalSign length encoding", () => {
    for (const [label, message] of [
      ["empty (0 bytes)", ""],
      ["single-digit (3 bytes)", "abc"],
      ["three-digit (123 bytes)", "a".repeat(123)],
    ] as const) {
      it(`approves a ${label} message`, async () => {
        const { lib, assertApproves } = await loadFixture(setupSafe);
        await assertApproves(
          encodeFunctionData({
            abi: lib.abi,
            functionName: "personalSign",
            args: [toHex(message)],
          }),
          hashMessage(message),
        );
      });
    }
  });

  describe("fallback calldata validation", () => {
    it("reverts InvalidCalldata when calldata is shorter than 0x64 bytes", async () => {
      const { lib, simulate } = await loadFixture(setupSafe);

      for (const shortData of [
        "0x",
        ALIASED_SELECTOR,
        concatHex([ALIASED_SELECTOR, `0x${"00".repeat(0x5f)}`]), // 0x63 bytes
      ] as const) {
        await viem.assertions.revertWithCustomError(
          simulate(shortData),
          lib,
          "InvalidCalldata",
        );
      }
    });

    it("reverts InvalidCalldata when any head pointer points past calldata or overflows", async () => {
      const { lib, simulate } = await loadFixture(setupSafe);
      // One zero length word at pointer 0x60; total calldata length = 0x84, max valid pointer = 0x60.
      const tail = wordHex(0n);

      const cases: [string, Hex][] = [
        [
          "domain pointer off-by-one",
          rawFallbackCall(0x61n, 0x60n, 0x60n, tail),
        ],
        [
          "domain pointer maxUint256",
          rawFallbackCall(maxUint256, 0x60n, 0x60n, tail),
        ],
        [
          "message pointer off-by-one",
          rawFallbackCall(0x60n, 0x61n, 0x60n, tail),
        ],
        [
          "message pointer maxUint256",
          rawFallbackCall(0x60n, maxUint256, 0x60n, tail),
        ],
        [
          "types pointer off-by-one",
          rawFallbackCall(0x60n, 0x60n, 0x61n, tail),
        ],
        [
          "types pointer maxUint256",
          rawFallbackCall(0x60n, 0x60n, maxUint256, tail),
        ],
      ];

      for (const [, data] of cases) {
        await viem.assertions.revertWithCustomError(
          simulate(data),
          lib,
          "InvalidCalldata",
        );
      }
    });

    it("reverts InvalidCalldata when any argument length exceeds remaining calldata or overflows", async () => {
      const { lib, simulate } = await loadFixture(setupSafe);

      // Tail starts at pointer 0x60 (empty word at 0x60, bad length word at 0x80)
      const emptyAt60 = wordHex(0n);
      const cases: [string, Hex][] = [
        // domain (itemSize = 1): 3 bytes remain after length word, length claims 4
        [
          "domain length off-by-one",
          rawFallbackCall(
            0x80n,
            0x60n,
            0x60n,
            concatHex([emptyAt60, wordHex(4n), "0x010203"]),
          ),
        ],
        [
          "domain length maxUint256",
          rawFallbackCall(
            0x80n,
            0x60n,
            0x60n,
            concatHex([emptyAt60, wordHex(maxUint256)]),
          ),
        ],
        // message (itemSize = 1): 3 bytes remain after length word, length claims 4
        [
          "message length off-by-one",
          rawFallbackCall(
            0x60n,
            0x80n,
            0x60n,
            concatHex([emptyAt60, wordHex(4n), "0x010203"]),
          ),
        ],
        [
          "message length maxUint256",
          rawFallbackCall(
            0x60n,
            0x80n,
            0x60n,
            concatHex([emptyAt60, wordHex(maxUint256)]),
          ),
        ],
        // types (itemSize = 0x60): 0x5f bytes remain after length word, length claims 1 node
        [
          "types length off-by-one",
          rawFallbackCall(
            0x60n,
            0x60n,
            0x80n,
            concatHex([emptyAt60, wordHex(1n), `0x${"00".repeat(0x5f)}`]),
          ),
        ],
        // huge types length that would overflow length * 0x60
        [
          "types length overflow",
          rawFallbackCall(
            0x60n,
            0x60n,
            0x80n,
            concatHex([emptyAt60, wordHex(maxUint256 / 0x60n + 1n)]),
          ),
        ],
      ];

      for (const [, data] of cases) {
        await viem.assertions.revertWithCustomError(
          simulate(data),
          lib,
          "InvalidCalldata",
        );
      }
    });

    it("rejects a visited TypeNode with an out-of-range encoding", async () => {
      const { lib, simulate } = await loadFixture(setupSafe);
      const encoded = encodeFunctionData({
        abi: lib.abi,
        functionName: "signTypedMessage",
        args: [
          encodedDomain,
          encodedMessage,
          typeNodes.map((node, i) =>
            i === typeNodes.length - 1 ? { ...node, encoding: 4 } : node,
          ),
        ],
      });
      const aliased = `${ALIASED_SELECTOR}${encoded.slice(10)}` as Hex;

      await viem.assertions.revertWithoutReason(simulate(aliased));
    });
  });

  describe("EIP-712 encoding", () => {
    async function assertTypedPreimage(
      domain: Hex,
      message: Hex,
      types: readonly TypeNode[],
      expectedDigest: Hex,
    ) {
      const { lib, domainSeparator, simulate } = await loadFixture(setupSafe);
      const result = await simulate(
        encodeFunctionData({
          abi: lib.abi,
          functionName: "safeTypedMessagePreimage",
          args: [domain, message, types],
        }),
      );
      const [preimage] = decodeAbiParameters([{ type: "bytes" }], result);
      assert.equal(preimage, expectedPreimage(domainSeparator, expectedDigest));
    }

    it("hashes all primitive types, including negative ints and empty strings/bytes", async () => {
      const primitivesTypeHash = keccak256(
        toBytes(
          "Primitives(address addr,uint8 small,uint256 big,int256 signedVal,bool flag,bytes4 shortBytes,bytes32 fixedBytes,string text,bytes raw)",
        ),
      );
      const nodes = withDefaultDomain(primitivesTypeHash, (root) => [
        { parent: root, encoding: Encoding.Word, typeHash: zeroHash },
        { parent: root, encoding: Encoding.Word, typeHash: zeroHash },
        { parent: root, encoding: Encoding.Word, typeHash: zeroHash },
        { parent: root, encoding: Encoding.Word, typeHash: zeroHash },
        { parent: root, encoding: Encoding.Word, typeHash: zeroHash },
        { parent: root, encoding: Encoding.Word, typeHash: zeroHash },
        { parent: root, encoding: Encoding.Word, typeHash: zeroHash },
        { parent: root, encoding: Encoding.Buffer, typeHash: zeroHash },
        { parent: root, encoding: Encoding.Buffer, typeHash: zeroHash },
      ]);
      const types = {
        Primitives: [
          { name: "addr", type: "address" },
          { name: "small", type: "uint8" },
          { name: "big", type: "uint256" },
          { name: "signedVal", type: "int256" },
          { name: "flag", type: "bool" },
          { name: "shortBytes", type: "bytes4" },
          { name: "fixedBytes", type: "bytes32" },
          { name: "text", type: "string" },
          { name: "raw", type: "bytes" },
        ],
      } as const;
      const abiParams = [
        { type: "address" },
        { type: "uint8" },
        { type: "uint256" },
        { type: "int256" },
        { type: "bool" },
        { type: "bytes4" },
        { type: "bytes32" },
        { type: "string" },
        { type: "bytes" },
      ] as const;

      for (const message of [
        {
          addr: "0x000000000000000000000000000000000000abcd" as const,
          small: 7,
          big: 10n ** 30n,
          signedVal: -42n,
          flag: true,
          shortBytes: "0x12345678" as const,
          fixedBytes: keccak256("0x01"),
          text: "hello world",
          raw: "0xdeadbeef" as const,
        },
        {
          addr: "0x0000000000000000000000000000000000000000" as const,
          small: 0,
          big: 0n,
          signedVal: 0n,
          flag: false,
          shortBytes: "0x00000000" as const,
          fixedBytes: zeroHash,
          text: "",
          raw: "0x" as const,
        },
      ]) {
        const digest = hashTypedData({
          domain: typedData.domain,
          types,
          primaryType: "Primitives",
          message,
        });
        const encoded = encodeAbiParameters(abiParams, [
          message.addr,
          message.small,
          message.big,
          message.signedVal,
          message.flag,
          message.shortBytes,
          message.fixedBytes,
          message.text,
          message.raw,
        ]);
        await assertTypedPreimage(encodedDomain, encoded, nodes, digest);
      }
    });

    it("hashes empty domain and empty message root structs", async () => {
      const emptyDomainTypeHash = keccak256(toBytes("EIP712Domain()"));
      const emptyMessageTypeHash = keccak256(toBytes("Empty()"));
      const digest = hashTypedData({
        domain: {},
        types: { Empty: [] },
        primaryType: "Empty",
        message: {},
      });

      await assertTypedPreimage(
        "0x",
        "0x",
        [
          {
            parent: 0n,
            encoding: Encoding.Tuple,
            typeHash: emptyDomainTypeHash,
          },
          {
            parent: 1n,
            encoding: Encoding.Tuple,
            typeHash: emptyMessageTypeHash,
          },
        ],
        digest,
      );
    });

    it("hashes nested static structs inlined in the parent head", async () => {
      const innerTypeHash = keccak256(
        toBytes("Inner(address account,uint256 amount)"),
      );
      const outerTypeHash = keccak256(
        toBytes(
          "Outer(Inner inner,uint256 tag)Inner(address account,uint256 amount)",
        ),
      );
      const message = {
        inner: {
          account: "0x00000000000000000000000000000000000000aa" as const,
          amount: 999n,
        },
        tag: 42n,
      };
      const digest = hashTypedData({
        domain: typedData.domain,
        types: {
          Outer: [
            { name: "inner", type: "Inner" },
            { name: "tag", type: "uint256" },
          ],
          Inner: [
            { name: "account", type: "address" },
            { name: "amount", type: "uint256" },
          ],
        },
        primaryType: "Outer",
        message,
      });
      const encoded = encodeAbiParameters(
        [
          {
            type: "tuple",
            components: [{ type: "address" }, { type: "uint256" }],
          },
          { type: "uint256" },
        ],
        [[message.inner.account, message.inner.amount], message.tag],
      );
      // Indices: 0=domain, 1=Outer, 2..3=domain fields, 4=Inner, 5=tag, 6..7=Inner fields
      const nodes = withDefaultDomain(outerTypeHash, (root) => [
        { parent: root, encoding: Encoding.Tuple, typeHash: innerTypeHash },
        { parent: root, encoding: Encoding.Word, typeHash: zeroHash },
        { parent: 4n, encoding: Encoding.Word, typeHash: zeroHash },
        { parent: 4n, encoding: Encoding.Word, typeHash: zeroHash },
      ]);

      await assertTypedPreimage(encodedDomain, encoded, nodes, digest);
    });

    it("hashes nested dynamic structs and deeply nested mixed structs", async () => {
      const leafTypeHash = keccak256(
        toBytes("Leaf(address owner,uint256 nonce)"),
      );
      const dynLeafTypeHash = keccak256(
        toBytes("DynLeaf(string label,bytes payload)"),
      );
      const midATypeHash = keccak256(
        toBytes("MidA(string tag,Leaf leaf)Leaf(address owner,uint256 nonce)"),
      );
      const midBTypeHash = keccak256(
        toBytes(
          "MidB(uint256 id,DynLeaf dyn)DynLeaf(string label,bytes payload)",
        ),
      );
      const deepTypeHash = keccak256(
        toBytes(
          "Deep(MidA a,MidB b)DynLeaf(string label,bytes payload)Leaf(address owner,uint256 nonce)MidA(string tag,Leaf leaf)MidB(uint256 id,DynLeaf dyn)",
        ),
      );
      const message = {
        a: {
          tag: "alpha",
          leaf: {
            owner: "0x0000000000000000000000000000000000000001" as const,
            nonce: 7n,
          },
        },
        b: {
          id: 99n,
          dyn: {
            label: "beta",
            payload: "0xcafe" as const,
          },
        },
      };
      const digest = hashTypedData({
        domain: typedData.domain,
        types: {
          Deep: [
            { name: "a", type: "MidA" },
            { name: "b", type: "MidB" },
          ],
          MidA: [
            { name: "tag", type: "string" },
            { name: "leaf", type: "Leaf" },
          ],
          MidB: [
            { name: "id", type: "uint256" },
            { name: "dyn", type: "DynLeaf" },
          ],
          Leaf: [
            { name: "owner", type: "address" },
            { name: "nonce", type: "uint256" },
          ],
          DynLeaf: [
            { name: "label", type: "string" },
            { name: "payload", type: "bytes" },
          ],
        },
        primaryType: "Deep",
        message,
      });
      const encoded = encodeAbiParameters(
        [
          {
            type: "tuple",
            components: [
              { type: "string" },
              {
                type: "tuple",
                components: [{ type: "address" }, { type: "uint256" }],
              },
            ],
          },
          {
            type: "tuple",
            components: [
              { type: "uint256" },
              {
                type: "tuple",
                components: [{ type: "string" }, { type: "bytes" }],
              },
            ],
          },
        ],
        [
          [message.a.tag, [message.a.leaf.owner, message.a.leaf.nonce]],
          [message.b.id, [message.b.dyn.label, message.b.dyn.payload]],
        ],
      );
      // 0=domain, 1=Deep, 2..3=domain fields
      // 4=MidA, 5=MidB
      // 6=MidA.tag, 7=MidA.leaf, 8=Leaf.owner, 9=Leaf.nonce
      // 10=MidB.id, 11=MidB.dyn, 12=DynLeaf.label, 13=DynLeaf.payload
      const nodes = withDefaultDomain(deepTypeHash, (root) => [
        { parent: root, encoding: Encoding.Tuple, typeHash: midATypeHash }, // 4
        { parent: root, encoding: Encoding.Tuple, typeHash: midBTypeHash }, // 5
        { parent: 4n, encoding: Encoding.Buffer, typeHash: zeroHash }, // 6
        { parent: 4n, encoding: Encoding.Tuple, typeHash: leafTypeHash }, // 7
        { parent: 7n, encoding: Encoding.Word, typeHash: zeroHash }, // 8
        { parent: 7n, encoding: Encoding.Word, typeHash: zeroHash }, // 9
        { parent: 5n, encoding: Encoding.Word, typeHash: zeroHash }, // 10
        { parent: 5n, encoding: Encoding.Tuple, typeHash: dynLeafTypeHash }, // 11
        { parent: 11n, encoding: Encoding.Buffer, typeHash: zeroHash }, // 12
        { parent: 11n, encoding: Encoding.Buffer, typeHash: zeroHash }, // 13
      ]);

      await assertTypedPreimage(encodedDomain, encoded, nodes, digest);
    });

    it("hashes fixed-size arrays (static, dynamic, and struct elements) as typeHash-less Tuples", async () => {
      const leafTypeHash = keccak256(
        toBytes("Leaf(address owner,uint256 nonce)"),
      );
      const fixedArraysTypeHash = keccak256(
        toBytes(
          "FixedArrays(uint256[2] nums,string[2] labels,Leaf[2] leaves)Leaf(address owner,uint256 nonce)",
        ),
      );
      const message = {
        nums: [10n, 20n] as const,
        labels: ["first", "second"] as const,
        leaves: [
          {
            owner: "0x0000000000000000000000000000000000000001" as const,
            nonce: 1n,
          },
          {
            owner: "0x0000000000000000000000000000000000000002" as const,
            nonce: 2n,
          },
        ] as const,
      };
      const digest = hashTypedData({
        domain: typedData.domain,
        types: {
          FixedArrays: [
            { name: "nums", type: "uint256[2]" },
            { name: "labels", type: "string[2]" },
            { name: "leaves", type: "Leaf[2]" },
          ],
          Leaf: [
            { name: "owner", type: "address" },
            { name: "nonce", type: "uint256" },
          ],
        },
        primaryType: "FixedArrays",
        message,
      });
      const encoded = encodeAbiParameters(
        [
          { type: "uint256[2]" },
          { type: "string[2]" },
          {
            type: "tuple[2]",
            components: [{ type: "address" }, { type: "uint256" }],
          },
        ],
        [
          message.nums,
          message.labels,
          [
            [message.leaves[0].owner, message.leaves[0].nonce],
            [message.leaves[1].owner, message.leaves[1].nonce],
          ],
        ],
      );
      // 0=domain, 1=FixedArrays, 2..3=domain fields
      // 4=nums(Tuple,0), 5=labels(Tuple,0), 6=leaves(Tuple,0)
      // 7..8=nums[0..1], 9..10=labels[0..1]
      // 11=leaves[0], 12=leaves[1], 13..14=leaves[0] fields, 15..16=leaves[1] fields
      const nodes = withDefaultDomain(fixedArraysTypeHash, (root) => [
        { parent: root, encoding: Encoding.Tuple, typeHash: zeroHash }, // 4
        { parent: root, encoding: Encoding.Tuple, typeHash: zeroHash }, // 5
        { parent: root, encoding: Encoding.Tuple, typeHash: zeroHash }, // 6
        { parent: 4n, encoding: Encoding.Word, typeHash: zeroHash }, // 7
        { parent: 4n, encoding: Encoding.Word, typeHash: zeroHash }, // 8
        { parent: 5n, encoding: Encoding.Buffer, typeHash: zeroHash }, // 9
        { parent: 5n, encoding: Encoding.Buffer, typeHash: zeroHash }, // 10
        { parent: 6n, encoding: Encoding.Tuple, typeHash: leafTypeHash }, // 11
        { parent: 6n, encoding: Encoding.Tuple, typeHash: leafTypeHash }, // 12
        { parent: 11n, encoding: Encoding.Word, typeHash: zeroHash }, // 13
        { parent: 11n, encoding: Encoding.Word, typeHash: zeroHash }, // 14
        { parent: 12n, encoding: Encoding.Word, typeHash: zeroHash }, // 15
        { parent: 12n, encoding: Encoding.Word, typeHash: zeroHash }, // 16
      ]);

      await assertTypedPreimage(encodedDomain, encoded, nodes, digest);
    });

    it("hashes dynamic arrays (empty, dynamic primitives, static/dynamic structs, nested arrays)", async () => {
      const leafTypeHash = keccak256(
        toBytes("Leaf(address owner,uint256 nonce)"),
      );
      const personTypeHash = keccak256(
        toBytes("Person(string name,address wallet)"),
      );
      const arraysTypeHash = keccak256(
        toBytes(
          "Arrays(uint256[] emptyNums,string[] strings,bytes[] blobs,Leaf[] staticStructs,Person[] dynamicStructs,Person[] emptyStructs,uint256[][] matrix,string[][] stringMatrix)Leaf(address owner,uint256 nonce)Person(string name,address wallet)",
        ),
      );
      const message = {
        emptyNums: [] as bigint[],
        strings: ["one", "", "three"],
        blobs: ["0x", "0xabcd"] as Hex[],
        staticStructs: [
          {
            owner: "0x0000000000000000000000000000000000000001" as const,
            nonce: 11n,
          },
          {
            owner: "0x0000000000000000000000000000000000000002" as const,
            nonce: 22n,
          },
        ],
        dynamicStructs: [
          {
            name: "Alice",
            wallet: "0x000000000000000000000000000000000000000a" as const,
          },
          {
            name: "Bob",
            wallet: "0x000000000000000000000000000000000000000b" as const,
          },
        ],
        emptyStructs: [] as { name: string; wallet: `0x${string}` }[],
        matrix: [[1n, 2n], [], [3n]],
        stringMatrix: [["a", "b"], [""]],
      };
      const digest = hashTypedData({
        domain: typedData.domain,
        types: {
          Arrays: [
            { name: "emptyNums", type: "uint256[]" },
            { name: "strings", type: "string[]" },
            { name: "blobs", type: "bytes[]" },
            { name: "staticStructs", type: "Leaf[]" },
            { name: "dynamicStructs", type: "Person[]" },
            { name: "emptyStructs", type: "Person[]" },
            { name: "matrix", type: "uint256[][]" },
            { name: "stringMatrix", type: "string[][]" },
          ],
          Leaf: [
            { name: "owner", type: "address" },
            { name: "nonce", type: "uint256" },
          ],
          Person: [
            { name: "name", type: "string" },
            { name: "wallet", type: "address" },
          ],
        },
        primaryType: "Arrays",
        message,
      });
      const encoded = encodeAbiParameters(
        [
          { type: "uint256[]" },
          { type: "string[]" },
          { type: "bytes[]" },
          {
            type: "tuple[]",
            components: [{ type: "address" }, { type: "uint256" }],
          },
          {
            type: "tuple[]",
            components: [{ type: "string" }, { type: "address" }],
          },
          {
            type: "tuple[]",
            components: [{ type: "string" }, { type: "address" }],
          },
          { type: "uint256[][]" },
          { type: "string[][]" },
        ],
        [
          message.emptyNums,
          message.strings,
          message.blobs as Hex[],
          message.staticStructs.map((l) => [l.owner, l.nonce] as const),
          message.dynamicStructs.map((p) => [p.name, p.wallet] as const),
          [],
          message.matrix,
          message.stringMatrix,
        ],
      );
      // 0=domain, 1=Arrays, 2..3=domain fields
      // 4=emptyNums, 5=strings, 6=blobs, 7=staticStructs, 8=dynamicStructs, 9=emptyStructs, 10=matrix, 11=stringMatrix
      const nodes = withDefaultDomain(arraysTypeHash, (root) => [
        { parent: root, encoding: Encoding.Array, typeHash: zeroHash }, // 4
        { parent: root, encoding: Encoding.Array, typeHash: zeroHash }, // 5
        { parent: root, encoding: Encoding.Array, typeHash: zeroHash }, // 6
        { parent: root, encoding: Encoding.Array, typeHash: zeroHash }, // 7
        { parent: root, encoding: Encoding.Array, typeHash: zeroHash }, // 8
        { parent: root, encoding: Encoding.Array, typeHash: zeroHash }, // 9
        { parent: root, encoding: Encoding.Array, typeHash: zeroHash }, // 10
        { parent: root, encoding: Encoding.Array, typeHash: zeroHash }, // 11
        { parent: 4n, encoding: Encoding.Word, typeHash: zeroHash }, // 12
        { parent: 5n, encoding: Encoding.Buffer, typeHash: zeroHash }, // 13
        { parent: 6n, encoding: Encoding.Buffer, typeHash: zeroHash }, // 14
        { parent: 7n, encoding: Encoding.Tuple, typeHash: leafTypeHash }, // 15
        { parent: 15n, encoding: Encoding.Word, typeHash: zeroHash }, // 16
        { parent: 15n, encoding: Encoding.Word, typeHash: zeroHash }, // 17
        { parent: 8n, encoding: Encoding.Tuple, typeHash: personTypeHash }, // 18
        { parent: 18n, encoding: Encoding.Buffer, typeHash: zeroHash }, // 19
        { parent: 18n, encoding: Encoding.Word, typeHash: zeroHash }, // 20
        { parent: 9n, encoding: Encoding.Tuple, typeHash: personTypeHash }, // 21
        { parent: 21n, encoding: Encoding.Buffer, typeHash: zeroHash }, // 22
        { parent: 21n, encoding: Encoding.Word, typeHash: zeroHash }, // 23
        { parent: 10n, encoding: Encoding.Array, typeHash: zeroHash }, // 24
        { parent: 24n, encoding: Encoding.Word, typeHash: zeroHash }, // 25
        { parent: 11n, encoding: Encoding.Array, typeHash: zeroHash }, // 26
        { parent: 26n, encoding: Encoding.Buffer, typeHash: zeroHash }, // 27
      ]);

      await assertTypedPreimage(encodedDomain, encoded, nodes, digest);
    });
  });

  describe("EIP-712 encoding errors", () => {
    async function setupLib() {
      const lib = await viem.deployContract("SignTypedMessageLib");
      return { lib };
    }

    it("rejects an encoding outside the enum during ABI decoding", async () => {
      const { lib } = await loadFixture(setupLib);

      await viem.assertions.revertWithoutReason(
        lib.read.safeTypedMessagePreimage([
          encodedDomain,
          encodedMessage,
          typeNodes.map((node, i) =>
            i === typeNodes.length - 1 ? { ...node, encoding: 4 } : node,
          ),
        ]),
      );
    });

    it("reverts InvalidEIP712Encoding when types has fewer than 2 root entries", async () => {
      const { lib } = await loadFixture(setupLib);

      for (const badTypes of [[], [typeNodes[0]]] as const) {
        await viem.assertions.revertWithCustomError(
          lib.read.safeTypedMessagePreimage([
            encodedDomain,
            encodedMessage,
            badTypes,
          ]),
          lib,
          "InvalidEIP712Encoding",
        );
      }
    });

    it("reverts InvalidEIP712Encoding when domain or message root is not a Tuple with non-zero typeHash", async () => {
      const { lib } = await loadFixture(setupLib);

      for (const rootIndex of [0, 1] as const) {
        for (const patch of [
          { encoding: Encoding.Word },
          { encoding: Encoding.Buffer },
          { encoding: Encoding.Array },
          { typeHash: zeroHash },
        ]) {
          const badTypes = typeNodes.map((node, i) =>
            i === rootIndex ? { ...node, ...patch } : node,
          );
          await viem.assertions.revertWithCustomError(
            lib.read.safeTypedMessagePreimage([
              encodedDomain,
              encodedMessage,
              badTypes,
            ]),
            lib,
            "InvalidEIP712Encoding",
          );
        }
      }
    });

    it("reverts InvalidEIP712Encoding for an Array with a non-zero typeHash", async () => {
      const { lib } = await loadFixture(setupLib);
      const badTypes = typeNodes.map((node, i) =>
        i === 6 ? { ...node, typeHash: mailTypeHash } : node,
      );

      await viem.assertions.revertWithCustomError(
        lib.read.safeTypedMessagePreimage([
          encodedDomain,
          encodedMessage,
          badTypes,
        ]),
        lib,
        "InvalidEIP712Encoding",
      );
    });

    it("reverts InvalidEIP712Encoding for an Array with 0 or 2 children", async () => {
      const { lib } = await loadFixture(setupLib);

      // 0 children (remove element node at index 7)
      const zeroChildTypes = typeNodes.slice(0, 7);
      // 2 children (add a second child under array index 6)
      const twoChildTypes = [
        ...typeNodes,
        { parent: 6n, encoding: Encoding.Word, typeHash: zeroHash },
      ];

      for (const badTypes of [zeroChildTypes, twoChildTypes]) {
        await viem.assertions.revertWithCustomError(
          lib.read.safeTypedMessagePreimage([
            encodedDomain,
            encodedMessage,
            badTypes,
          ]),
          lib,
          "InvalidEIP712Encoding",
        );
      }
    });

    it("reverts InvalidEIP712Encoding for an empty nested Tuple", async () => {
      const { lib } = await loadFixture(setupLib);

      for (const nestedTypeHash of [zeroHash, mailTypeHash]) {
        const badTypes = withDefaultDomain(mailTypeHash, (root) => [
          { parent: root, encoding: Encoding.Tuple, typeHash: nestedTypeHash },
        ]);
        await viem.assertions.revertWithCustomError(
          // A valid offset prevents a missing head word from masking the tuple error.
          lib.read.safeTypedMessagePreimage([
            encodedDomain,
            wordHex(0x20n),
            badTypes,
          ]),
          lib,
          "InvalidEIP712Encoding",
        );
      }
    });

    it("reverts InvalidEIP712Encoding when a Buffer's length exceeds calldata", async () => {
      const { lib } = await loadFixture(setupLib);
      const singleStringTypes = withDefaultDomain(
        keccak256(toBytes("Msg(string s)")),
        (root) => [
          { parent: root, encoding: Encoding.Buffer, typeHash: zeroHash },
        ],
      );
      // Offset 0x20, length 0x20, but only 4 bytes of data present
      const truncatedBuffer = concatHex([
        wordHex(0x20n),
        wordHex(0x20n),
        "0xdeadbeef",
      ]);

      await viem.assertions.revertWithCustomError(
        lib.read.safeTypedMessagePreimage([
          encodedDomain,
          truncatedBuffer,
          singleStringTypes,
        ]),
        lib,
        "InvalidEIP712Encoding",
      );
    });

    it("reverts InvalidEIP712Encoding when a dynamic tailOffset points backwards or into its own head slot", async () => {
      const { lib } = await loadFixture(setupLib);
      const twoFieldsTypes = withDefaultDomain(
        keccak256(toBytes("Msg(uint256 a,string s)")),
        (root) => [
          { parent: root, encoding: Encoding.Word, typeHash: zeroHash },
          { parent: root, encoding: Encoding.Buffer, typeHash: zeroHash },
        ],
      );
      // Head slot for `s` is at headOffset = 0x20, so tailOffset must be >= 0x40
      for (const badOffset of [0n, 0x20n, 0x3fn]) {
        const badMessage = concatHex([
          wordHex(1n),
          wordHex(badOffset),
          wordHex(0n),
        ]);
        await viem.assertions.revertWithCustomError(
          lib.read.safeTypedMessagePreimage([
            encodedDomain,
            badMessage,
            twoFieldsTypes,
          ]),
          lib,
          "InvalidEIP712Encoding",
        );
      }
    });

    it("reverts InvalidEIP712Encoding on truncated domain/message words or out-of-bounds tailOffset", async () => {
      const { lib } = await loadFixture(setupLib);
      const singleWordTypes = withDefaultDomain(
        keccak256(toBytes("Msg(uint256 a)")),
        (root) => [
          { parent: root, encoding: Encoding.Word, typeHash: zeroHash },
        ],
      );
      const singleStringTypes = withDefaultDomain(
        keccak256(toBytes("Msg(string s)")),
        (root) => [
          { parent: root, encoding: Encoding.Buffer, typeHash: zeroHash },
        ],
      );

      // Truncated domain (31 bytes)
      await viem.assertions.revertWithCustomError(
        lib.read.safeTypedMessagePreimage([
          `0x${"00".repeat(31)}` as Hex,
          wordHex(1n),
          singleWordTypes,
        ]),
        lib,
        "InvalidEIP712Encoding",
      );
      // Truncated message (31 bytes)
      await viem.assertions.revertWithCustomError(
        lib.read.safeTypedMessagePreimage([
          encodedDomain,
          `0x${"00".repeat(31)}` as Hex,
          singleWordTypes,
        ]),
        lib,
        "InvalidEIP712Encoding",
      );
      // tailOffset past message length
      await viem.assertions.revertWithCustomError(
        lib.read.safeTypedMessagePreimage([
          encodedDomain,
          wordHex(0x40n),
          singleStringTypes,
        ]),
        lib,
        "InvalidEIP712Encoding",
      );
    });
  });

  describe("through Roles", () => {
    async function setupRoleSigner() {
      const [owner, member] = await viem.getWalletClients();
      const { publicClient, safe, lib, domainSeparator, isValidSignature } =
        await setupSafe();
      const roles = await deployRolesMod(
        owner.account.address,
        safe.address,
        safe.address,
      );
      await safe.enableModule(roles.address);

      const roleKey = keccak256(toBytes("SIGNER"));
      await roles.write.grantRole([
        roleKey,
        member.account.address,
        0n,
        0n,
        0n,
      ]);

      // Pin domain, types, and message.to via Roles Evaluator on an aliased selector
      const domainCap = capture();
      const toCap = capture();
      const typesCap = capture();
      const encodedTypesBody = slice(
        encodeAbiParameters(
          [
            {
              type: "tuple[]",
              components: [
                { type: "uint256" },
                { type: "uint8" },
                { type: "bytes32" },
              ],
            },
          ],
          [typeNodes.map((n) => [n.parent, n.encoding, n.typeHash] as const)],
        ),
        32,
      );
      const condition = await packCondition({
        shape: calldata(
          tuple(
            buffer({ as: domainCap }),
            buffer(
              { leadingBytes: 0 },
              tuple(word({ as: toCap }), buffer(), array(word())),
            ),
            array({ as: typesCap }, tuple(word(), word(), word())),
          ),
        ),
        rule: and(
          eq(domainCap, encodedDomain),
          eq(uint(toCap), uint(typedData.message.to)),
          eq(typesCap, encodedTypesBody),
        ),
      });

      await roles.write.allowFunction([
        roleKey,
        lib.address,
        ALIASED_SELECTOR,
        condition,
        ExecutionOptions.DelegateCall,
      ]);

      const signAsMember = (args: typeof typedMessageArgs) => {
        const encoded = encodeFunctionData({
          abi: lib.abi,
          functionName: "signTypedMessage",
          args,
        });
        const aliased = `${ALIASED_SELECTOR}${encoded.slice(10)}` as Hex;
        return roles.write.execTransactionWithRole(
          [lib.address, 0n, aliased, 1, roleKey],
          { account: member.account },
        );
      };

      const assertDenied = async (
        args: typeof typedMessageArgs,
        digest: Hex,
      ) => {
        await viem.assertions.revertWithCustomErrorWithArgs(
          signAsMember(args),
          roles,
          "ConditionViolation",
          [Status.NotEqual],
        );
        assert.equal(
          await publicClient.readContract({
            ...safe,
            functionName: "signedMessages",
            args: [keccak256(expectedPreimage(domainSeparator, digest))],
          }),
          0n,
        );
        await assert.rejects(isValidSignature(digest), NOT_APPROVED);
      };

      return {
        safe,
        lib,
        domainSeparator,
        isValidSignature,
        signAsMember,
        assertDenied,
      };
    }

    it("allows a role member to sign constrained typed data via an aliased selector", async () => {
      const { safe, lib, domainSeparator, isValidSignature, signAsMember } =
        await loadFixture(setupRoleSigner);
      await assert.rejects(isValidSignature(typedDigest), NOT_APPROVED);
      await viem.assertions.emitWithArgs(
        signAsMember(typedMessageArgs),
        { abi: lib.abi, address: safe.address },
        "SignMsg",
        [keccak256(expectedPreimage(domainSeparator, typedDigest))],
      );
      assert.equal(await isValidSignature(typedDigest), APPROVED);
    });

    it("rejects a changed EIP-712 domain", async () => {
      const { assertDenied } = await loadFixture(setupRoleSigner);
      const domain = { ...typedData.domain, chainId: 2n };
      const otherDomain = encodeAbiParameters(
        [{ type: "string" }, { type: "uint256" }],
        [domain.name, domain.chainId],
      );
      await assertDenied(
        [otherDomain, encodedMessage, typeNodes],
        hashTypedData({ ...typedData, domain }),
      );
    });

    it("rejects a changed message recipient", async () => {
      const { assertDenied } = await loadFixture(setupRoleSigner);
      const otherTo = "0x0000000000000000000000000000000000000002" as const;
      const otherMessage = encodeAbiParameters(
        [{ type: "address" }, { type: "string" }, { type: "uint256[]" }],
        [otherTo, typedData.message.contents, typedData.message.ids],
      );
      const otherDigest = hashTypedData({
        ...typedData,
        message: { ...typedData.message, to: otherTo },
      });
      await assertDenied([encodedDomain, otherMessage, typeNodes], otherDigest);
    });

    it("rejects a changed primary type with the same fields", async () => {
      const { assertDenied } = await loadFixture(setupRoleSigner);
      const letterTypeHash = keccak256(
        toBytes("Letter(address to,string contents,uint256[] ids)"),
      );
      const tamperedTypes = typeNodes.map((n, i) =>
        i === 1 ? { ...n, typeHash: letterTypeHash } : n,
      );
      await assertDenied(
        [encodedDomain, encodedMessage, tamperedTypes],
        hashTypedData({
          ...typedData,
          types: { Letter: typedData.types.Mail },
          primaryType: "Letter",
        }),
      );
    });
  });
});
