"""Match complete origin laps with observed left-right reflections on an exact direction tape."""
import argparse
from collections import Counter
from pathlib import Path

# Bytes encode N, E, S, W in order. A vertical-axis reflection fixes the start pose.
MIRROR = bytes.maketrans(bytes(range(4)), bytes((0, 3, 2, 1)))
DX = (0, 1, 0, -1)
DY = (1, 0, -1, 0)


def measure(tape):
    words = Counter()
    biases = {}
    x = y = opening = bias = 0
    for end, d in enumerate(tape, 1):
        if x == 0:
            bias += DX[d]
        x += DX[d]
        y += DY[d]
        if x == y == d == 0:
            word = tape[opening:end]
            words[word] += 1
            biases[word] = bias
            opening, bias = end, 0
    if opening != len(tape):
        raise ValueError("interval must end at the north-facing origin")
    paired_laps = paired_exits = residual_east = residual_west = 0
    for word, count in words.items():
        reflected = word.translate(MIRROR)
        pairs = min(count, words[reflected])
        delta = biases[word]
        if pairs and (reflected == word or biases[reflected] != -delta):
            raise ValueError("invalid reflected-lap match")
        # Each observed orientation accounts for its own half of every match.
        paired_laps += pairs
        paired_exits += pairs * abs(delta)
        residual_east += (count-pairs) * max(0, delta)
        residual_west += (count-pairs) * max(0, -delta)
    print(f"laps={sum(words.values())} distinct_words={len(words)} "
          f"matched_laps={paired_laps} matched_absolute_bias={paired_exits} "
          f"remaining_east={residual_east} remaining_west={residual_west}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tape", type=Path)
    cli.add_argument("offset", type=int)
    cli.add_argument("length", type=int)
    args = cli.parse_args()
    if min(args.offset, args.length) < 0:
        cli.error("offset and length must be nonnegative")
    with args.tape.open("rb") as source:
        source.seek(args.offset)
        data = source.read(args.length)
    if len(data) != args.length:
        cli.error("short tape")
    measure(data)
