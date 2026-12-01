"""Independent finite checks for repdigit moduli and base-b zero-one multiples."""
from collections import deque
from math import comb, prod


def repunit(b, k):
    return (b**k - 1) // (b - 1)


def least_by_bfs(b, n):
    """Explore remainder states in increasing word length, then digit order."""
    first = 1 % n
    previous = {first: None}
    queue = deque([first])
    while queue:
        rem = queue.popleft()
        if rem == 0:
            break
        for bit in (0, 1):
            new = (b * rem + bit) % n
            if new not in previous:
                previous[new] = (rem, bit)
                queue.append(new)
    assert 0 in previous
    value, place, rem = 0, 1, 0
    while previous[rem] is not None:
        rem, bit = previous[rem]
        value += bit * place
        place *= b
    return place + value


def check_words(b, k, c, length):
    n = c * repunit(b, k)
    gap = min(k*c, b-1)
    counts = [0] * (length+1)
    moduli = [pow(b, i, n) for i in range(length)]
    rem = weight = mask = minimum_weight_words = 0
    columns = [0] * k
    for index in range(1, 1 << length):
        new_mask = index ^ (index >> 1)
        i = (mask ^ new_mask).bit_length()-1
        sign = 1 if new_mask & (1 << i) else -1
        rem = (rem + sign*moduli[i]) % n
        weight += sign
        columns[i % k] += sign
        mask = new_mask
        if rem:
            continue
        counts[new_mask.bit_length()] += 1
        assert any(weight >= k*c*u and (weight-k*c*u) % (b-1) == 0
                   for u in range(1, (b-1)//c+1))
        assert (weight == k*c) == all(x == c for x in columns)
        minimum_weight_words += weight == k*c
    def balanced_count(bound):
        return prod(comb((bound+k-1-j)//k, c) for j in range(k))
    assert minimum_weight_words == balanced_count(length)
    for bound in range(min(length, k*c + gap-1)+1):
        assert sum(counts[:bound+1]) == balanced_count(bound)
    return (1 << length) - 1


def split_witness(b, k, c, u, steps):
    n = c * repunit(b, k)
    columns = [c*u] * k
    for _ in range(steps):
        j = next(i for i, v in enumerate(columns) if v)
        columns[j] -= 1
        columns[(j-1) % k] += b
    support = [j+k*t for j, a in enumerate(columns) for t in range(a)]
    assert len(support) == k*c*u + (b-1)*steps
    assert len(support) == len(set(support))
    assert sum(pow(b, i, n) for i in support) % n == 0


if __name__ == '__main__':
    bfs_cases = words = constructions = 0
    for b in range(2, 14):
        for k in range(1, 9):
            for c in range(1, b):
                if (b-1) % c:
                    continue
                n = c*repunit(b, k)
                if n <= 30000:
                    assert least_by_bfs(b, n) == repunit(b, k*c)
                    bfs_cases += 1
                if k <= 5 and b <= 9:
                    words += check_words(b, k, c, min(16, k*c+4))
                for u in range(1, (b-1)//c+1):
                    for steps in (0, 1, 2, 7, 19):
                        split_witness(b, k, c, u, steps)
                        constructions += 1
    print(f'{bfs_cases} independent shortest-word searches, {words:,} binary supports, '
          f'{constructions:,} constructive weight checks')
