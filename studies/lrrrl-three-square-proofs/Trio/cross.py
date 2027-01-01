from direct import histories
from generate import search, profiles

for letter, profile in zip("abd", profiles, strict=True):
    data = histories(*profile)

    def value(z):
        if letter == "a":
            return (z[2] >> 3) & 1
        return (z[1] & 1) + (z[3] & 1) + (letter == "b" and (z[0] >> 3) & 1)

    values = set(map(value, data))
    assert values == ({0} if letter == "a" else {1})
    rows = search(*profile, letter)
    print(letter, len(rows), "states", len(data), "joint records, scores", values)
    assert rows[-1][1] == sum(1 << v for v in values)
