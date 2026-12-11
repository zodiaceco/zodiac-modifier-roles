import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import {
  decodeAbiParameters,
  encodeAbiParameters,
  encodeFunctionData,
  encodePacked,
  hashMessage,
  hashTypedData,
  keccak256,
  toBytes,
  toHex,
  zeroHash,
  type Hex,
} from "viem";

import { network } from "../network.ts";
import { Encoding } from "../evaluator-next/shape.ts";

const connection = await network.create();
const { viem, networkHelpers } = connection;
const { loadFixture } = networkHelpers;

const SAFE_MESSAGE_TYPEHASH = keccak256(toBytes("SafeMessage(bytes message)"));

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

const typeNodes = [
  { parent: 0n, encoding: Encoding.Tuple, typeHash: domainTypeHash },
  { parent: 1n, encoding: Encoding.Tuple, typeHash: mailTypeHash },
  { parent: 0n, encoding: Encoding.Buffer, typeHash: zeroHash },
  { parent: 0n, encoding: Encoding.Word, typeHash: zeroHash },
  { parent: 1n, encoding: Encoding.Word, typeHash: zeroHash },
  { parent: 1n, encoding: Encoding.Buffer, typeHash: zeroHash },
  { parent: 1n, encoding: Encoding.Array, typeHash: zeroHash },
  { parent: 6n, encoding: Encoding.Word, typeHash: zeroHash },
] as const;

const typedDigest = hashTypedData(typedData);

/** A 32-byte digest as the bytes `SafeMessage` wraps: `abi.encode(digest)`. */
const wrapDigest = (digest: Hex) =>
  encodeAbiParameters([{ type: "bytes32" }], [digest]);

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

describe("SignTypedMessageLib", () => {
  after(async () => {
    await connection.close();
  });

  async function setup() {
    const safe = await viem.deployContract("MockSafe");
    const lib = await viem.deployContract("SignTypedMessageLib");
    const domainSeparator = await safe.read.domainSeparator();

    return { safe, lib, domainSeparator };
  }

  it("safeMessagePreimage builds the SafeMessage approval preimage", async () => {
    const { safe, lib, domainSeparator } = await loadFixture(setup);
    const message = "0x1234abcd" as const;

    const data = encodeFunctionData({
      abi: lib.abi,
      functionName: "safeMessagePreimage",
      args: [message],
    });
    const { result } = await safe.simulate.delegateCall([lib.address, data]);
    const [preimage] = decodeAbiParameters([{ type: "bytes" }], result);

    assert.equal(preimage, expectedPreimage(domainSeparator, message));
  });

  it("safeTypedMessagePreimage hashes EIP-712 typed data into a SafeMessage preimage", async () => {
    const { safe, lib, domainSeparator } = await loadFixture(setup);

    const data = encodeFunctionData({
      abi: lib.abi,
      functionName: "safeTypedMessagePreimage",
      args: [encodedDomain, encodedMessage, typeNodes],
    });
    const { result } = await safe.simulate.delegateCall([lib.address, data]);
    const [preimage] = decodeAbiParameters([{ type: "bytes" }], result);

    assert.equal(
      preimage,
      expectedPreimage(domainSeparator, wrapDigest(typedDigest)),
    );
  });

  it("safeTypedMessagePreimage rejects an encoding outside the enum", async () => {
    const { safe, lib } = await loadFixture(setup);

    const data = encodeFunctionData({
      abi: lib.abi,
      functionName: "safeTypedMessagePreimage",
      args: [
        encodedDomain,
        encodedMessage,
        typeNodes.map((node, i) =>
          i === typeNodes.length - 1 ? { ...node, encoding: 4 } : node,
        ),
      ],
    });
    await viem.assertions.revertWithoutReason(
      safe.simulate.delegateCall([lib.address, data]),
    );
  });

  it("signMessage marks raw bytes as signed in SafeStorage", async () => {
    const { safe, lib, domainSeparator } = await loadFixture(setup);
    const message = "0xdeadbeef" as const;
    const expectedHash = keccak256(expectedPreimage(domainSeparator, message));

    const data = encodeFunctionData({
      abi: lib.abi,
      functionName: "signMessage",
      args: [message],
    });
    await safe.write.delegateCall([lib.address, data]);

    assert.equal(await safe.read.isSigned([expectedHash]), true);
  });

  it("personalSign marks an EIP-191 message as signed in SafeStorage", async () => {
    const { safe, lib, domainSeparator } = await loadFixture(setup);
    const message = "hello safe";
    const expectedHash = keccak256(
      expectedPreimage(domainSeparator, wrapDigest(hashMessage(message))),
    );

    const data = encodeFunctionData({
      abi: lib.abi,
      functionName: "personalSign",
      args: [toHex(message)],
    });
    await safe.write.delegateCall([lib.address, data]);

    assert.equal(await safe.read.isSigned([expectedHash]), true);
  });

  it("signTypedMessage marks an EIP-712 typed message as signed in SafeStorage", async () => {
    const { safe, lib, domainSeparator } = await loadFixture(setup);
    const expectedHash = keccak256(
      expectedPreimage(domainSeparator, wrapDigest(typedDigest)),
    );

    const data = encodeFunctionData({
      abi: lib.abi,
      functionName: "signTypedMessage",
      args: [encodedDomain, encodedMessage, typeNodes],
    });
    await safe.write.delegateCall([lib.address, data]);

    assert.equal(await safe.read.isSigned([expectedHash]), true);
  });

  it("fallback dispatches aliased selectors to signTypedMessage", async () => {
    const { safe, lib, domainSeparator } = await loadFixture(setup);
    const expectedHash = keccak256(
      expectedPreimage(domainSeparator, wrapDigest(typedDigest)),
    );

    const encoded = encodeFunctionData({
      abi: lib.abi,
      functionName: "signTypedMessage",
      args: [encodedDomain, encodedMessage, typeNodes],
    });
    const aliased = `0x11223344${encoded.slice(10)}` as Hex;
    await safe.write.delegateCall([lib.address, aliased]);

    assert.equal(await safe.read.isSigned([expectedHash]), true);
  });
});
