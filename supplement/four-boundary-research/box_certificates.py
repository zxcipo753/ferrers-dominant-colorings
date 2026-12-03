"""Build and replay all-scale certificates left open by the analytic strip test."""
import argparse
import gzip
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from dilation_certificate import certify, search, tasks


def census_rows(path):
    for row in path.read_text().splitlines():
        data = list(map(int, row.split()))
        if data[-1] == -1:
            yield data[:4], data[4:8]


def key(h, w):
    return ','.join(map(str, [*h, *w]))


def run(args):
    build = args.operation == 'find'
    seeds = {}
    if build and args.prechecked:
        with gzip.open(args.prechecked, 'rt') as stream:
            seeds = json.load(stream)
    if build:
        result = {}
    else:
        with gzip.open(args.certificates, 'rt') as stream:
            result = json.load(stream)
    proved, count, seen, missed = 0, 0, set(), []
    for h, w in census_rows(args.census):
        name = key(h, w)
        assert name not in seen
        seen.add(name)
        if build:
            result[name] = seeds.get(name) or {}
        vectors = result[name]
        if not build and vectors is None:
            missed.append(name)
            continue
        checked = set()
        for index, margin, equal, upper in tasks(h, w):
            if build and index not in vectors:
                try:
                    vectors[index] = search(margin, equal, upper, args.limit)
                except RuntimeError:
                    result[name] = None
                    missed.append(name)
                    break
            certify(margin, equal, upper, vectors[index])
            checked.add(index)
        else:
            assert checked == set(vectors)
            proved += 1
            count += len(checked)
    assert seen == result.keys()
    if build:
        with gzip.open(args.certificates, 'wt') as stream:
            json.dump(result, stream, separators=(',', ':'))
    print(f'{proved} rays proved for all scales with {count} coefficient vectors; '
          f'{len(missed)} unresolved.')
    if missed:
        print('First unresolved:', missed[:4])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('operation', choices=['find', 'verify'])
    parser.add_argument('census', type=Path)
    parser.add_argument('certificates', type=Path)
    parser.add_argument('--limit', type=float, default=2)
    parser.add_argument('--prechecked', type=Path)
    run(parser.parse_args())
