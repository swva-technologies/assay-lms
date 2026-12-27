#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Extract the HSS/LMS test cases of RFC 8554 (Appendix F) and RFC 9858 (Appendix A) from the
RFC text into vector sets in the ACVP JSON layout, for `lake exe vectors`.

Usage: extract_rfc_vectors.py RFC_TEXT RFC_NUMBER OUT_JSON

Each test case becomes one test with the hex fields publicKey, message and signature (every
value of the figure concatenated, as the RFCs specify) and, where the RFC gives the private
key, seeds and idents (one per level, top level first).
"""
import json
import re
import sys

NAMED = re.compile(r"^   ([A-Za-z][A-Za-z0-9\[\]\-_ ]*?)\s+([0-9a-f]{2,})(\s.*)?$")
CONT = re.compile(r"^\s{10,}([0-9a-f]{2,})(\s+\|.*)?$")
HEAD_8554 = re.compile(r"^   Test Case (\d) (Public Key|Message|Signature|Private Key)$")
CASE_9858 = re.compile(r"^A\.(\d)\.  ")
CAPTION_9858 = re.compile(r"Figure \d+: (Private Key|Public Key|Message|Signature) for")
KEYS = {"Public Key": "publicKey", "Message": "message", "Signature": "signature",
        "Private Key": "private"}


def entries(lines):
    """The (name, hex) values of a block, continuation lines appended to the last name."""
    out = []
    for line in lines:
        m = NAMED.match(line)
        if m:
            out.append([m.group(1).strip(), m.group(2)])
            continue
        m = CONT.match(line)
        if m and out:
            out[-1][1] += m.group(1)
    return out


def record(case, kind, block):
    vals = entries(block)
    if kind == "private":
        case["seeds"] = [h for n, h in vals if n == "SEED"]
        case["idents"] = [h for n, h in vals if n == "I"]
    else:
        case[KEYS[kind] if kind in KEYS else kind] = "".join(h for _, h in vals)


def parse_8554(lines):
    cases, cur, kind, block = {}, None, None, []
    for line in lines + ["Acknowledgements"]:
        m = HEAD_8554.match(line)
        if m or line.startswith("Acknowledgements"):
            if cur is not None:
                record(cases.setdefault(cur, {}), KEYS[kind], block)
            if not m:
                break
            cur, kind, block = int(m.group(1)), m.group(2), []
        elif cur is not None:
            block.append(line)
    return cases


def parse_9858(lines):
    cases, cur, block = {}, None, []
    for line in lines:
        m = CASE_9858.match(line)
        if m:
            cur, block = int(m.group(1)), []
            continue
        m = CAPTION_9858.search(line)
        if m and cur is not None:
            record(cases.setdefault(cur, {}), KEYS[m.group(1)], block)
            block = []
        elif cur is not None:
            block.append(line)
    return cases


def main():
    text, number, out = sys.argv[1], sys.argv[2], sys.argv[3]
    lines = open(text, encoding="utf-8").read().splitlines()
    if number == "8554":
        start = next(i for i, l in enumerate(lines) if l.startswith("Appendix F.  Test Cases"))
        cases = parse_8554(lines[start:])
    elif number == "9858":
        start = next(i for i, l in enumerate(lines) if l.startswith("Appendix A.  Test Cases"))
        cases = parse_9858(lines[start:])
    else:
        sys.exit(f"unknown RFC {number}")
    tests = []
    for k in sorted(cases):
        t = {"tcId": k}
        t.update(cases[k])
        for field in ("publicKey", "message", "signature"):
            if not t.get(field):
                sys.exit(f"RFC {number} test case {k}: no {field}")
        tests.append(t)
    vs = {"vsId": 0, "algorithm": "HSS", "mode": "sigGen", "revision": f"RFC{number}",
          "isSample": False, "testGroups": [{"tgId": 1, "testType": "AFT", "tests": tests}]}
    with open(out, "w", encoding="utf-8") as f:
        json.dump(vs, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()
