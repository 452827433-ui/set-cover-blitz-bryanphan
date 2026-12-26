import os

SCALE = 720720
INV_SCALE = [0] + [SCALE // k for k in range(1, 41)]
POW2 = [1 << i for i in range(40)]


def reduce_root(rem, sets):
    bit_cnt = int.bit_count
    picked = 0
    while rem:
        c1 = c2 = 0
        for s in sets:
            c2 |= c1 & s
            c1 |= s
        if c1 != rem:
            return -1, 0, []
        uniq = c1 & ~c2
        if uniq:
            fcov = 0
            for s in sets:
                if s & uniq:
                    picked += 1
                    fcov |= s
            rem &= ~fcov
            if not rem:
                return picked, 0, []
            sets = list({x for s in sets if (x := s & rem)})
            continue

        # Fast row dominance: skip when all subsets have identical size
        szs = [bit_cnt(s) for s in sets]
        min_sz = min(szs)
        max_sz = max(szs)
        if min_sz < max_sz:
            order = sorted(zip(szs, sets), reverse=True)
            kept = []
            by_bit = {}
            changed = False
            prev_sz = max_sz
            pending = []
            for sz, s in order:
                if sz < prev_sz:
                    for ps in pending:
                        m = ps
                        while m:
                            b = m & -m
                            lst = by_bit.get(b)
                            if lst is None:
                                by_bit[b] = [ps]
                            else:
                                lst.append(ps)
                            m ^= b
                    pending = []
                    prev_sz = sz
                if sz < max_sz:
                    bucket = by_bit.get(s & -s)
                    if bucket is not None:
                        dom = False
                        for k in bucket:
                            if not (s & ~k):
                                dom = True
                                break
                        if dom:
                            changed = True
                            continue
                kept.append(s)
                if sz > min_sz:
                    pending.append(s)
            if changed:
                sets = kept
                continue

        # Column dominance when some element has freq <= 3 or M <= 40
        c1 = c2 = c3 = 0
        for s in sets:
            c3 |= c2 & s
            c2 |= c1 & s
            c1 |= s
        if (c1 & ~c3) or len(sets) <= 40:
            cov_map = {}
            for i, s in enumerate(sets):
                bi = 1 << i
                m = s
                while m:
                    b = m & -m
                    cov_map[b] = cov_map.get(b, 0) | bi
                    m ^= b
            elems = sorted(cov_map.items(), key=lambda kv: bit_cnt(kv[1]))
            drop_mask = 0
            by_sub = {}
            for eb, cm in elems:
                bucket = by_sub.get(cm & -cm)
                dom = False
                if bucket is not None:
                    for kc in bucket:
                        if not (kc & ~cm):
                            dom = True
                            break
                if dom:
                    drop_mask |= eb
                else:
                    m = cm
                    while m:
                        sb = m & -m
                        lst = by_sub.get(sb)
                        if lst is None:
                            by_sub[sb] = [cm]
                        else:
                            lst.append(cm)
                        m ^= sb
            if drop_mask:
                rem &= ~drop_mask
                sets = list({x for s in sets if (x := s & rem)})
                continue
        break
    return picked, rem, sets


def solve_component(rem, sets):
    if not rem:
        return 0
    if rem in sets:
        return 1

    bit_cnt = int.bit_count
    inv_sc = INV_SCALE
    sets.sort(key=bit_cnt, reverse=True)
    u = bit_cnt(rem)

    # Fast 2-cover check
    if len(sets) >= 2 and bit_cnt(sets[0]) + bit_cnt(sets[1]) >= u:
        c1 = c2 = c3 = c4 = 0
        for s in sets:
            c4 |= c3 & s
            c3 |= c2 & s
            c2 |= c1 & s
            c1 |= s
        rb = (c2 & ~c3) or (c3 & ~c4) or rem
        b0 = rb & -rb
        min_s1 = u - bit_cnt(sets[0])
        for s1 in sets:
            if (s1 & b0) and bit_cnt(s1) >= min_s1:
                need = rem ^ s1
                for s2 in sets:
                    if not (need & ~s2):
                        return 2

    # Fast greedy upper bound
    ub = 0
    cur = rem
    while cur:
        best_s = 0
        best_c = 0
        for s in sets:
            c = bit_cnt(s & cur)
            if c > best_c:
                best_c = c
                best_s = s
        cur &= ~best_s
        ub += 1
    if ub <= 3:
        return ub

    # LB 1: top-k sizes
    acc = 0
    lb = 0
    for s in sets:
        acc += bit_cnt(s)
        lb += 1
        if acc >= u:
            break
    if lb < 3:
        lb = 3

    # LB 2: O(M) bitwise fractional dual lower bound
    unseen = rem
    ys = 0
    for s in sets:
        hit = s & unseen
        if hit:
            ys += bit_cnt(hit) * inv_sc[bit_cnt(s)]
            unseen ^= hit
            if not unseen:
                break
    dlb = (ys + SCALE - 1) // SCALE
    if dlb > lb:
        lb = dlb

    # LB 3: greedy disjoint element packing lower bound
    if lb < ub:
        conf = {}
        for s in sets:
            m = s
            while m:
                b = m & -m
                conf[b] = conf.get(b, 0) | s
                m ^= b
        av = rem
        plb = 0
        for b in sorted(conf.keys(), key=lambda x: bit_cnt(conf[x])):
            if av & b:
                plb += 1
                av &= ~conf[b]
                if not av:
                    break
        if plb > lb:
            lb = plb

    if lb >= ub:
        return ub

    # Renumber elements by ascending (max_covering_subset_size, sum_covering_subset_size)
    # so rb & -rb automatically selects the tightest minimum-frequency element in O(1)
    max_cov = {}
    sum_cov = {}
    for s in sets:
        sz = bit_cnt(s)
        m = s
        while m:
            b = m & -m
            if b not in max_cov:
                max_cov[b] = sz
                sum_cov[b] = sz
            else:
                sum_cov[b] += sz
            m ^= b
    ebits = sorted(max_cov.keys(), key=lambda b: (max_cov[b], sum_cov[b]))
    b2n = {eb: 1 << i for i, eb in enumerate(ebits)}
    new_sets = []
    for s in sets:
        ns = 0
        m = s
        while m:
            b = m & -m
            ns |= b2n[b]
            m ^= b
        new_sets.append(ns)
    sets = new_sets
    rem = (1 << u) - 1

    def dfs(rem_m, cur_s, budget):
        is_sorted = False
        while True:
            if not rem_m:
                return True
            if budget == 0 or not cur_s:
                return False
            if budget == 1:
                return rem_m in cur_s

            rem_cnt = bit_cnt(rem_m)

            if budget == 2:
                c1 = c2 = c3 = c4 = 0
                max_sz = 0
                for s in cur_s:
                    c4 |= c3 & s
                    c3 |= c2 & s
                    c2 |= c1 & s
                    c1 |= s
                    sz = bit_cnt(s)
                    if sz > max_sz:
                        max_sz = sz
                if c1 != rem_m:
                    return False
                if max_sz == rem_cnt:
                    return True
                uniq = c1 & ~c2
                if uniq:
                    fcov = 0
                    for s in cur_s:
                        if s & uniq:
                            budget -= 1
                            if budget < 0:
                                return False
                            fcov |= s
                    rem_m &= ~fcov
                    if not rem_m:
                        return True
                    if budget == 0:
                        return False
                    for s in cur_s:
                        if not (rem_m & ~s):
                            return True
                    return False
                if max_sz * 2 < rem_cnt:
                    return False
                rb = (c2 & ~c3) or (c3 & ~c4)
                best_b = (rb & -rb) if rb else (rem_m & -rem_m)
                min_s1 = rem_cnt - max_sz
                for s1 in cur_s:
                    if (s1 & best_b) and bit_cnt(s1) >= min_s1:
                        need = rem_m ^ s1
                        for s2 in cur_s:
                            if not (need & ~s2):
                                return True
                return False

            # budget >= 3: sort + top-budget sum + binary-search slack pruning BEFORE vertical adder
            if not is_sorted:
                cur_s.sort(key=bit_cnt, reverse=True)
                is_sorted = True
            s0 = bit_cnt(cur_s[0])
            if s0 == rem_cnt:
                return True
            if s0 * budget < rem_cnt:
                return False

            n_s = len(cur_s)
            if n_s > budget:
                top_b1 = sum(map(bit_cnt, cur_s[:budget - 1]))
                if top_b1 + bit_cnt(cur_s[budget - 1]) < rem_cnt:
                    return False
                min_need = rem_cnt - top_b1
                if min_need > 1 and bit_cnt(cur_s[-1]) < min_need:
                    lo = 0
                    hi = n_s
                    while lo < hi:
                        mid = (lo + hi) >> 1
                        if bit_cnt(cur_s[mid]) >= min_need:
                            lo = mid + 1
                        else:
                            hi = mid
                    if lo == 0:
                        return False
                    cur_s = cur_s[:lo]
            else:
                if sum(map(bit_cnt, cur_s)) < rem_cnt:
                    return False

            # 6-bit parallel vertical adder: O(M) dead-end + forced + min-freq (2..6)
            c1 = c2 = c3 = c4 = c5 = c6 = 0
            for s in cur_s:
                c6 |= c5 & s
                c5 |= c4 & s
                c4 |= c3 & s
                c3 |= c2 & s
                c2 |= c1 & s
                c1 |= s
            if c1 != rem_m:
                return False
            uniq = c1 & ~c2
            if uniq:
                fcov = 0
                for s in cur_s:
                    if s & uniq:
                        budget -= 1
                        if budget < 0:
                            return False
                        fcov |= s
                rem_m &= ~fcov
                if not rem_m:
                    return True
                if budget == 0:
                    return False
                if budget == 1:
                    for s in cur_s:
                        if not (rem_m & ~s):
                            return True
                    return False
                cur_s = [x for s in cur_s if (x := s & rem_m)]
                is_sorted = False
                continue

            # O(M) Bitwise Dual Lower Bound (cur_s is sorted desc)
            if budget >= 4:
                unseen = rem_m
                ys = 0
                for s in cur_s:
                    hit = s & unseen
                    if hit:
                        ys += bit_cnt(hit) * inv_sc[bit_cnt(s)]
                        unseen ^= hit
                        if not unseen:
                            break
                if ys > budget * SCALE:
                    return False

            rb = (c2 & ~c3) or (c3 & ~c4) or (c4 & ~c5) or (c5 & ~c6)
            best_b = (rb & -rb) if rb else (rem_m & -rem_m)

            cands = [s for s in cur_s if s & best_b]
            pool = [s for s in cur_s if not (s & best_b)]
            n_c = len(cands)
            pool.extend(reversed(cands))
            nb = budget - 1
            for _ in range(n_c):
                s = pool.pop()
                nrem = rem_m ^ s
                if not nrem:
                    return True
                child = [x for t in pool if (x := t & nrem)]
                if dfs(nrem, child, nb):
                    return True
            return False

    for limit in range(lb, ub):
        if dfs(rem, sets[:], limit):
            return limit
    return ub


def solve_instance(u, sets_raw):
    full = (1 << u) - 1
    union = 0
    uniq = set()
    for s in sets_raw:
        if s:
            union |= s
            uniq.add(s)
    if union != full:
        return -1
    if full in uniq:
        return 1

    picked, rem, sets = reduce_root(full, list(uniq))
    if picked < 0:
        return -1
    if not rem:
        return picked

    total = picked
    left = rem
    while left:
        comp = left & -left
        while True:
            nxt = comp
            for s in sets:
                if s & nxt:
                    nxt |= s
            if nxt == comp:
                break
            comp = nxt
        if comp == left:
            total += solve_component(left, sets)
            break
        comp_sets = [s for s in sets if s & comp]
        total += solve_component(comp, comp_sets)
        left &= ~comp
        sets = [s for s in sets if not (s & comp)]
    return total


def solve_bytes(raw):
    nums = list(map(int, raw.split()))
    idx = 0
    t = nums[idx]
    idx += 1
    pow2 = POW2
    out = []
    for _ in range(t):
        u = nums[idx]
        m = nums[idx + 1]
        idx += 2
        sets_raw = []
        for _ in range(m):
            k = nums[idx]
            idx += 1
            mask = 0
            end = idx + k
            for j in range(idx, end):
                mask |= pow2[nums[j]]
            idx = end
            sets_raw.append(mask)
        out.append(str(solve_instance(u, sets_raw)))
    return ('\n'.join(out) + '\n').encode()


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    for name in os.listdir(in_dir):
        if name.endswith(".in"):
            with open(f"{in_dir}/{name}", "rb", buffering=0) as f:
                raw = f.read()
            res = solve_bytes(raw)
            with open(f"{out_dir}/{name[:-3]}.out", "wb", buffering=0) as f:
                f.write(res)
            break


if __name__ == '__main__':
    main()
