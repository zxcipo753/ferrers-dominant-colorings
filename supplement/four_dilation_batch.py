"""Build or verify dilation certificates for the four-length boundary sample."""
import argparse
import gzip
import json
from pathlib import Path

from dilation_certificate import certify, search, tasks


def build(cases, seconds):
    proved, unresolved = [], []
    for heights, widths, _ in cases:
        witness = {}
        for key, margins, equal, upper in tasks(heights, widths):
            try:
                witness[key] = search(margins, equal, upper, seconds)
            except RuntimeError as error:
                unresolved.append([heights, widths, key, str(error)])
                break
        else:
            proved.append([heights, widths, witness])
    return {"proved": proved, "unresolved": unresolved}


def verify(cases, doc):
    templates = {(tuple(h), tuple(w)) for h, w, _ in cases}
    handled = [(tuple(row[0]), tuple(row[1]))
               for group in ("proved", "unresolved") for row in doc[group]]
    assert len(handled) == len(templates) and set(handled) == templates
    vector_count = 0
    for heights, widths, witness in doc["proved"]:
        keys = set()
        for key, margins, equal, upper in tasks(heights, widths):
            certify(margins, equal, upper, witness[key])
            keys.add(key)
        assert keys == set(witness)
        vector_count += len(keys)
    print(f"All positive scales certified for {len(doc['proved'])} templates "
          f"using {vector_count} integer vectors. "
          f"Unresolved by this certificate search: {len(doc['unresolved'])}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=["find", "verify"])
    parser.add_argument("sample", type=Path)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("--seconds", type=float, default=2.0)
    args = parser.parse_args()
    cases = json.loads(args.sample.read_text())["cases"]
    if args.operation == "find":
        doc = build(cases, args.seconds)
        with gzip.open(args.certificates, "wt", encoding="utf-8") as stream:
            json.dump(doc, stream, separators=(",", ":"))
    else:
        with gzip.open(args.certificates, "rt", encoding="utf-8") as stream:
            doc = json.load(stream)
    verify(cases, doc)


if __name__ == "__main__":
    main()
