"""Compare every unpruned root bitset against independently computed corner histories."""

from direct import histories, score, prove, profiles
from generate import search, profiles as roots

assert roots == [profiles[i] for i in (0, 1, 3)]
for letter, profile in zip("abd", roots, strict=True):
    data = histories(*profile)
    if letter == "a":
        values = {32 * (z[1] // 16) + z[3] + 64 * (1 + score(z[2])) for z in data}
    elif letter == "b":
        values = {32 * (z[3] // 16) + z[1] for z in data}
    else:
        values = {score(z[0]) + 1 for z in data}
    R = search(*profile, letter)
    assert sum(1 << v for v in values) == R[-1][1]
    print(
        letter,
        len(R),
        "states",
        len(data),
        "records",
        len(values),
        "distinct root codes",
    )
prove()
