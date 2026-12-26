import os
from functools import reduce
from itertools import repeat
from operator import and_, or_

SCALE = 720720
INV_SCALE = [0] + [SCALE // k for k in range(1, 41)]
POW2 = [1 << i for i in range(40)]
BITS8 = tuple(tuple(i for i in range(8) if m & (1 << i)) for m in range(256))


def solve_bytes(raw):
    bit_cnt = int.bit_count
    pow2_get = POW2.__getitem__
    bits8 = BITS8
    inv_sc = INV_SCALE

    nums = list(map(int, raw.split()))
    t = nums[0]
    idx = 1
    out = []

    for _ in range(t):
        u = nums[idx]
        m = nums[idx + 1]
        idx += 2
        m2els = {}
        for _ in range(m):
            k = nums[idx]
            idx += 1
            if k:
                els = nums[idx:idx + k]
                idx += k
                m2els[sum(map(pow2_get, els))] = els

        full = (1 << u) - 1
        if reduce(or_, m2els, 0) != full:
            out.append('-1')
            continue
        if full in m2els:
            out.append('1')
            continue

        # Exact preprocessing: forced elements + row dominance (no redundant dom pass)
        rem = full
        sets = list(m2els.keys())
        picked = 0
        rem_changed = False
        dom_clean = False
        while rem:
            c1 = c2 = 0
            for s in sets:
                c2 |= c1 & s
                c1 |= s
            if c1 != rem:
                picked = -1
                break
            uq = c1 & ~c2
            if uq:
                fcov = 0
                for s in sets:
                    if s & uq:
                        picked += 1
                        fcov |= s
                rem &= ~fcov
                rem_changed = True
                dom_clean = False
                if not rem:
                    break
                sets = list(set(filter(None, map(and_, sets, repeat(rem)))))
                continue
            if not dom_clean:
                szs = list(map(bit_cnt, sets))
                mn = min(szs)
                mx = max(szs)
                if mx > mn:
                    order = sorted(zip(szs, sets), reverse=True)
                    kept = []
                    prev_kept = []
                    pending = []
                    prev_sz = mx
                    changed = False
                    for sz, s in order:
                        if sz < prev_sz:
                            prev_kept.extend(pending)
                            pending = []
                            prev_sz = sz
                        if prev_kept and s in map(and_, prev_kept, repeat(s)):
                            changed = True
                            continue
                        kept.append(s)
                        if sz > mn:
                            pending.append(s)
                    if changed:
                        sets = kept
                        dom_clean = True
                        continue
            break

        if picked < 0:
            out.append('-1')
            continue
        if not rem:
            out.append(str(picked))
            continue

        # Solve each connected component independently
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
                cs = sets
                left = 0
            else:
                cs = [s for s in sets if s & comp]
                left &= ~comp
                sets = [s for s in sets if not (s & comp)]

            if comp in cs:
                total += 1
                continue

            cs.sort(key=bit_cnt, reverse=True)
            cu = bit_cnt(comp)
            cm = len(cs)
            s_szs = list(map(bit_cnt, cs))
            s0r = s_szs[0]
            pref = [0] * (cm + 1)
            acc = 0
            for j, sz in enumerate(s_szs):
                acc += sz
                pref[j + 1] = acc

            # Greedy upper bound
            ub = 0
            cur = comp
            while cur:
                covs = list(map(bit_cnt, map(and_, cs, repeat(cur))))
                cur &= ~cs[covs.index(max(covs))]
                ub += 1
            if ub <= 2:
                total += ub
                continue

            # Fast exact 2-cover check
            if cm >= 2 and pref[2] >= cu:
                c1 = c2 = c3 = 0
                for s in cs:
                    c3 |= c2 & s
                    c2 |= c1 & s
                    c1 |= s
                rb = (c2 & ~c3) or comp
                b0 = rb & -rb
                ms1 = cu - s0r
                f2 = False
                for j, s1 in enumerate(cs):
                    if (s1 & b0) and s_szs[j] >= ms1:
                        need = comp ^ s1
                        if need in map(and_, cs, repeat(need)):
                            f2 = True
                            break
                if f2:
                    total += 2
                    continue
            if ub == 3:
                total += 3
                continue

            # Lower bounds: top-k cardinality sum + fractional dual
            lb = 3
            for k in range(3, cm + 1):
                if pref[k] >= cu:
                    lb = k
                    break
            unseen = comp
            ys = 0
            for j, s in enumerate(cs):
                hit = s & unseen
                if hit:
                    ys += bit_cnt(hit) * inv_sc[s_szs[j]]
                    unseen ^= hit
                    if not unseen:
                        break
            dlb = (ys + SCALE - 1) // SCALE
            if dlb > lb:
                lb = dlb
            if lb >= ub:
                total += ub
                continue

            # Renumber elements by ascending (frequency, sum of covering subset sizes)
            # so r & -r always yields the tightest lowest-frequency uncovered element in O(1)
            if not rem_changed and comp == full:
                els_list = [m2els[s] for s in cs]
                freq_a = [0] * u
                sumc_a = [0] * u
                for j, els in enumerate(els_list):
                    sz = s_szs[j]
                    for e in els:
                        freq_a[e] += 1
                        sumc_a[e] += sz
                e_ord = sorted(range(u), key=lambda e: (freq_a[e], sumc_a[e]))
                comp_n = (1 << u) - 1
            else:
                freq_a = [0] * u
                sumc_a = [0] * u
                els_list = []
                for j, s in enumerate(cs):
                    sz = s_szs[j]
                    els = []
                    sh = 0
                    mm = s
                    while mm:
                        b8 = mm & 255
                        if b8:
                            for bi in bits8[b8]:
                                e = sh + bi
                                els.append(e)
                                freq_a[e] += 1
                                sumc_a[e] += sz
                        mm >>= 8
                        sh += 8
                    els_list.append(els)
                act = [e for e in range(u) if freq_a[e]]
                e_ord = sorted(act, key=lambda e: (freq_a[e], sumc_a[e]))
                comp_n = (1 << cu) - 1

            e2bit = [0] * u
            for i, e in enumerate(e_ord):
                e2bit[e] = 1 << i
            e2get = e2bit.__getitem__
            en_lists = [[] for _ in range(u)]
            en_apps = [lst.append for lst in en_lists]
            cf_a = [0] * u
            for els in els_list:
                ns = sum(map(e2get, els))
                nns = ~ns
                for e in els:
                    en_apps[e](nns)
                    cf_a[e] |= ns
            elem_not = {1 << i: tuple(en_lists[e]) for i, e in enumerate(e_ord)}
            not_conf = {1 << i: ~cf_a[e] for i, e in enumerate(e_ord)}
            nc_get = not_conf.__getitem__
            en_get = elem_not.__getitem__

            # Greedy conflict-disjoint element packing lower bound
            av = comp_n
            mis0 = 0
            while av:
                av &= nc_get(av & -av)
                mis0 += 1
            if mis0 > lb:
                lb = mis0
            if lb >= ub:
                total += ub
                continue

            # Stage 1: Exact lowest-bit BFS up to frontier cap=128
            frontier = [comp_n]
            ans_c = ub
            done = False
            stopped_k = 0
            stopped_nxt = None
            for k in range(1, ub):
                rp = ub - 1 - k
                if rp == 0:
                    for r in frontier:
                        if bit_cnt(r) <= s0r:
                            for x in en_get(r & -r):
                                if not (r & x):
                                    ans_c = k
                                    done = True
                                    break
                            if done:
                                break
                    done = True
                    break
                if rp == 1:
                    hk1 = False
                    for r in frontier:
                        for x in en_get(r & -r):
                            nr = r & x
                            if not nr:
                                ans_c = k
                                done = True
                                break
                            if not hk1 and bit_cnt(nr) <= s0r:
                                for y in en_get(nr & -nr):
                                    if not (nr & y):
                                        ans_c = k + 1
                                        hk1 = True
                                        break
                        if done:
                            break
                    done = True
                    break
                ml = pref[rp] if rp <= cm else cu
                if k < lb:
                    nxt = {
                        nr
                        for r in frontier
                        for x in en_get(r & -r)
                        if bit_cnt(nr := r & x) <= ml
                    }
                else:
                    nxt = set()
                    for r in frontier:
                        for x in en_get(r & -r):
                            nr = r & x
                            if not nr:
                                ans_c = k
                                done = True
                                break
                            if bit_cnt(nr) <= ml:
                                nxt.add(nr)
                        if done:
                            break
                    if done:
                        break
                if not nxt:
                    done = True
                    break
                if len(nxt) > 128:
                    stopped_k = k
                    stopped_nxt = nxt
                    break
                frontier = list(nxt)

            if done:
                total += ans_c
                continue

            # Stage 2: Bucket-sort frontier by uncovered count + width-24 continuation beam
            bks = [[] for _ in range(cu + 1)]
            for r in stopped_nxt:
                bks[bit_cnt(r)].append(r)
            front_sorted = []
            for bk in bks:
                if bk:
                    front_sorted.extend(bk)

            if stopped_k + 1 < ub:
                b_cur = front_sorted[:24]
                for bk in range(stopped_k + 1, ub):
                    rp = ub - 1 - bk
                    if rp == 0:
                        for r in b_cur:
                            if bit_cnt(r) <= s0r:
                                for x in en_get(r & -r):
                                    if not (r & x):
                                        ub = bk
                                        break
                                if ub == bk:
                                    break
                        break
                    if rp == 1:
                        hit = False
                        for r in b_cur:
                            for x in en_get(r & -r):
                                nr = r & x
                                if not nr:
                                    ub = bk
                                    hit = True
                                    break
                                if bit_cnt(nr) <= s0r:
                                    for y in en_get(nr & -nr):
                                        if not (nr & y):
                                            ub = bk + 1
                                            hit = True
                                            break
                                    if hit:
                                        break
                            if hit:
                                break
                        break
                    ml = pref[rp] if rp <= cm else cu
                    cbks = [set() for _ in range(ml + 1)]
                    hit = False
                    if bk < lb:
                        for r in b_cur:
                            for x in en_get(r & -r):
                                nr = r & x
                                c = bit_cnt(nr)
                                if c <= ml:
                                    cbks[c].add(nr)
                    else:
                        for r in b_cur:
                            for x in en_get(r & -r):
                                nr = r & x
                                if not nr:
                                    ub = bk
                                    hit = True
                                    break
                                c = bit_cnt(nr)
                                if c <= ml:
                                    cbks[c].add(nr)
                            if hit:
                                break
                        if hit:
                            break
                    b_cur = []
                    nw = 24
                    for cbk in cbks:
                        if cbk:
                            if len(cbk) <= nw:
                                b_cur.extend(cbk)
                                nw -= len(cbk)
                                if not nw:
                                    break
                            else:
                                b_cur.extend(list(cbk)[:nw])
                                break
                    if not b_cur:
                        break

            if lb >= ub:
                total += ub
                continue

            # Stage 3: Exact DFS with symmetric independent-slot must_1..must_b reduction
            # and direct 3-slot product evaluation
            ml2_g = pref[2] if cm >= 2 else cu
            ml3_g = pref[3] if cm >= 3 else cu

            def dfs2(r):
                e1 = r & -r
                m2 = r & nc_get(e1)
                if m2:
                    e2 = m2 & -m2
                    if m2 & nc_get(e2):
                        return False
                    m1 = r & nc_get(e2)
                    mb2 = bool(m2 & (m2 - 1))
                    if mb2 and bit_cnt(m2) > s0r:
                        return False
                    mb1 = bool(m1 & (m1 - 1))
                    if mb1 and bit_cnt(m1) > s0r:
                        return False
                    c2 = [y for y in en_get(e2) if not (m2 & y)] if mb2 else en_get(e2)
                    if not c2:
                        return False
                    c1 = [x for x in en_get(e1) if not (m1 & x)] if mb1 else en_get(e1)
                    if not c1:
                        return False
                    n1 = len(c1)
                    n2 = len(c2)
                    if n2 == 1:
                        nr = r & c2[0]
                        for x in c1:
                            if not (nr & x):
                                return True
                        return False
                    if n1 == 1:
                        nr = r & c1[0]
                        for y in c2:
                            if not (nr & y):
                                return True
                        return False
                    ca, cb_l = (c2, c1) if n2 < n1 else (c1, c2)
                    for xa in ca:
                        nr = r & xa
                        if bit_cnt(nr) <= s0r:
                            for xb in cb_l:
                                if not (nr & xb):
                                    return True
                    return False
                for x in en_get(e1):
                    nr = r & x
                    if bit_cnt(nr) <= s0r:
                        for y in en_get(nr & -nr):
                            if not (nr & y):
                                return True
                return False

            def dfs3(r):
                e1 = r & -r
                av1 = r & nc_get(e1)
                if av1:
                    e2 = av1 & -av1
                    av2 = av1 & nc_get(e2)
                    if av2:
                        e3 = av2 & -av2
                        nc3 = nc_get(e3)
                        if av2 & nc3:
                            return False
                        nc2 = nc_get(e2)
                        m2 = av1 & nc3
                        m1 = r & nc2 & nc3
                        mb3 = bool(av2 & (av2 - 1))
                        if mb3 and bit_cnt(av2) > s0r:
                            return False
                        mb2 = bool(m2 & (m2 - 1))
                        if mb2 and bit_cnt(m2) > s0r:
                            return False
                        mb1 = bool(m1 & (m1 - 1))
                        if mb1 and bit_cnt(m1) > s0r:
                            return False
                        c3 = [z for z in en_get(e3) if not (av2 & z)] if mb3 else en_get(e3)
                        if not c3:
                            return False
                        c2 = [y for y in en_get(e2) if not (m2 & y)] if mb2 else en_get(e2)
                        if not c2:
                            return False
                        c1 = [x for x in en_get(e1) if not (m1 & x)] if mb1 else en_get(e1)
                        if not c1:
                            return False
                        n1 = len(c1)
                        n2 = len(c2)
                        n3 = len(c3)
                        if n1 <= n2 and n1 <= n3:
                            ca = c1
                            cb_l, cc = (c2, c3) if n2 <= n3 else (c3, c2)
                        elif n2 <= n3:
                            ca = c2
                            cb_l, cc = (c1, c3) if n1 <= n3 else (c3, c1)
                        else:
                            ca = c3
                            cb_l, cc = (c1, c2) if n1 <= n2 else (c2, c1)
                        for xa in ca:
                            r1 = r & xa
                            if bit_cnt(r1) <= ml2_g:
                                for xb in cb_l:
                                    r2 = r1 & xb
                                    if bit_cnt(r2) <= s0r:
                                        for xc in cc:
                                            if not (r2 & xc):
                                                return True
                        return False
                for x in en_get(e1):
                    nr = r & x
                    if bit_cnt(nr) <= ml2_g and dfs2(nr):
                        return True
                return False

            def dfs4(r):
                e1 = r & -r
                av1 = r & nc_get(e1)
                if av1:
                    e2 = av1 & -av1
                    av2 = av1 & nc_get(e2)
                    if av2:
                        e3 = av2 & -av2
                        av3 = av2 & nc_get(e3)
                        if av3:
                            e4 = av3 & -av3
                            nc4 = nc_get(e4)
                            if av3 & nc4:
                                return False
                            nc3 = nc_get(e3)
                            nc2 = nc_get(e2)
                            m3 = av2 & nc4
                            m2 = av1 & nc3 & nc4
                            m1 = r & nc2 & nc3 & nc4
                            mb4 = bool(av3 & (av3 - 1))
                            if mb4 and bit_cnt(av3) > s0r:
                                return False
                            mb3 = bool(m3 & (m3 - 1))
                            if mb3 and bit_cnt(m3) > s0r:
                                return False
                            mb2 = bool(m2 & (m2 - 1))
                            if mb2 and bit_cnt(m2) > s0r:
                                return False
                            mb1 = bool(m1 & (m1 - 1))
                            if mb1 and bit_cnt(m1) > s0r:
                                return False
                            c4 = [w for w in en_get(e4) if not (av3 & w)] if mb4 else en_get(e4)
                            if not c4:
                                return False
                            c3 = [z for z in en_get(e3) if not (m3 & z)] if mb3 else en_get(e3)
                            if not c3:
                                return False
                            c2 = [y for y in en_get(e2) if not (m2 & y)] if mb2 else en_get(e2)
                            if not c2:
                                return False
                            c1 = [x for x in en_get(e1) if not (m1 & x)] if mb1 else en_get(e1)
                            if not c1:
                                return False
                            n1 = len(c1)
                            n2 = len(c2)
                            n3 = len(c3)
                            n4 = len(c4)
                            if n1 == 1 or n2 == 1 or n3 == 1 or n4 == 1:
                                nr = r
                                nb_f = 4
                                if n4 == 1:
                                    nr &= c4[0]
                                    nb_f -= 1
                                if n3 == 1:
                                    nr &= c3[0]
                                    nb_f -= 1
                                if n2 == 1:
                                    nr &= c2[0]
                                    nb_f -= 1
                                if n1 == 1:
                                    nr &= c1[0]
                                    nb_f -= 1
                                if nb_f == 0:
                                    return not nr
                                if nb_f == 1:
                                    rc_l = c1 if n1 > 1 else (c2 if n2 > 1 else (c3 if n3 > 1 else c4))
                                    if bit_cnt(nr) <= s0r:
                                        for x in rc_l:
                                            if not (nr & x):
                                                return True
                                    return False
                                if nb_f == 2:
                                    if bit_cnt(nr) <= ml2_g:
                                        rem_c = [c for n, c in ((n1, c1), (n2, c2), (n3, c3), (n4, c4)) if n > 1]
                                        ca, cb_l = (rem_c[0], rem_c[1]) if len(rem_c[0]) <= len(rem_c[1]) else (rem_c[1], rem_c[0])
                                        for xa in ca:
                                            r2 = nr & xa
                                            if bit_cnt(r2) <= s0r:
                                                for xb in cb_l:
                                                    if not (r2 & xb):
                                                        return True
                                    return False
                                if bit_cnt(nr) <= ml3_g:
                                    rem_c = sorted((c for n, c in ((n1, c1), (n2, c2), (n3, c3), (n4, c4)) if n > 1), key=len)
                                    ca, cb_l, cc = rem_c
                                    for xa in ca:
                                        r1 = nr & xa
                                        if bit_cnt(r1) <= ml2_g:
                                            for xb in cb_l:
                                                r2 = r1 & xb
                                                if bit_cnt(r2) <= s0r:
                                                    for xc in cc:
                                                        if not (r2 & xc):
                                                            return True
                                return False
                            cands = min((c1, c2, c3, c4), key=len)
                            for x in cands:
                                nr = r & x
                                if bit_cnt(nr) <= ml3_g and dfs3(nr):
                                    return True
                            return False
                for x in en_get(e1):
                    nr = r & x
                    if bit_cnt(nr) <= ml3_g and dfs3(nr):
                        return True
                return False

            def dfsh(r, b):
                e1 = r & -r
                av = r & nc_get(e1)
                k = 1
                while av and k < b - 1:
                    av &= nc_get(av & -av)
                    k += 1
                cands = None
                if av:
                    el = av & -av
                    if av & nc_get(el):
                        return False
                    if av & (av - 1):
                        if bit_cnt(av) > s0r:
                            return False
                        ct = [y for y in en_get(el) if not (av & y)]
                        if not ct:
                            return False
                        if len(ct) == 1:
                            nr = r & ct[0]
                            nb = b - 1
                            if bit_cnt(nr) <= pref[nb]:
                                return dfs4(nr) if nb == 4 else dfsh(nr, nb)
                            return False
                        c1 = en_get(e1)
                        cands = ct if len(ct) < len(c1) else c1
                if cands is None:
                    cands = en_get(e1)
                nb = b - 1
                ml = pref[nb]
                for x in cands:
                    nr = r & x
                    if bit_cnt(nr) <= ml:
                        if nb == 4:
                            if dfs4(nr):
                                return True
                        else:
                            if dfsh(nr, nb):
                                return True
                return False

            ans_c = ub
            for limit in range(max(lb, stopped_k + 1), ub):
                rem_b = limit - stopped_k
                ml_r = pref[rem_b] if rem_b <= cm else cu
                ok = False
                if rem_b == 1:
                    for r in front_sorted:
                        if bit_cnt(r) > s0r:
                            break
                        for y in en_get(r & -r):
                            if not (r & y):
                                ok = True
                                break
                        if ok:
                            break
                elif rem_b == 2:
                    for r in front_sorted:
                        if bit_cnt(r) > ml_r:
                            break
                        if dfs2(r):
                            ok = True
                            break
                elif rem_b == 3:
                    for r in front_sorted:
                        if bit_cnt(r) > ml_r:
                            break
                        if dfs3(r):
                            ok = True
                            break
                elif rem_b == 4:
                    for r in front_sorted:
                        if bit_cnt(r) > ml_r:
                            break
                        if dfs4(r):
                            ok = True
                            break
                else:
                    for r in front_sorted:
                        if bit_cnt(r) > ml_r:
                            break
                        if dfsh(r, rem_b):
                            ok = True
                            break
                if ok:
                    ans_c = limit
                    break
            total += ans_c
        out.append(str(total))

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
