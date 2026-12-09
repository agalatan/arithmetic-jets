"""Check simultaneous descent of residue embeddings in a finite-field model.

Model two marks on the affine line over F₂ by T² + T + 1 and T³ + T + 1.
Both are irreducible since neither has an F₂ root. Work inside F₆₄.
"""

from verify_split_degree import square


def mul(a, b, modulus=0b1000011):
    """Multiply binary polynomials modulo a monic polynomial."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == modulus.bit_length():
            a ^= modulus
    return result


def evaluate(poly, root):
    value = 0
    for bit in bin(poly)[2:]:
        value = mul(value, root) ^ int(bit)
    return value


def embeddings(poly, target):
    """An embedding is determined by the image of T. Check its full value table."""
    source = range(1 << (poly.bit_length() - 1))
    tables = set()
    for root in target:
        if evaluate(poly, root):
            continue
        table = tuple(evaluate(a, root) for a in source)
        assert table[:2] == (0, 1) and len(set(table)) == len(source)
        assert set(table) <= target
        for a in source:
            for b in source:
                assert table[a ^ b] == table[a] ^ table[b]
                assert table[mul(a, b, poly)] == mul(table[a], table[b])
        tables.add(table)
    return tables


def verify_splitting_existence() -> None:
    ambient = set(range(64))
    assert all(mul(a, a) == square(a) for a in ambient)
    prescribed = {a for a in ambient if square(square(a)) == a}
    quadratic, cubic = 0b111, 0b1011
    assert len(prescribed) == 4
    # The product already has roots over F₄, but its cubic component has none.
    assert len(embeddings(quadratic, prescribed)) == 2
    assert not embeddings(cubic, prescribed)

    for base, support, size in [
        (prescribed, (), 4),
        (prescribed, (quadratic,), 4),
        ({0, 1}, (cubic,), 8),
        (prescribed, (cubic,), 64),
        (prescribed, (quadratic, cubic), 64),
    ]:
        maps = {p: embeddings(p, ambient) for p in support}
        for p, tables in maps.items():
            assert len(tables) == p.bit_length() - 1
        # Adjoin the generator images to the prescribed field. A finite subring
        # of a field containing 1 is itself a field.
        field = base | {t[2] for tables in maps.values() for t in tables}
        while True:
            larger = {a ^ b for a in field for b in field}
            larger.update(mul(a, b) for a in field for b in field)
            if larger == field:
                break
            field = larger
        assert base <= field and len(field) == size
        # Inclusion back into F₆₄ must recover the full table of each embedding.
        assert {p: embeddings(p, field) for p in support} == maps


if __name__ == "__main__":
    verify_splitting_existence()
