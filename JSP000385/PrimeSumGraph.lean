import Mathlib.NumberTheory.LSeries.PrimesInAP
import JSP000385.ChebyshevInterval

/-!
# Connectivity of Tail Subgraphs of the Prime-Sum Graph

For any threshold `M : ℕ`, let `G_{>M}` be the graph on `{x : ℕ | M < x}` where
`x` and `y` are adjacent iff `x ≠ y` and `(x + y).Prime`.

Using `exists_prime_in_four_thirds` (from `ChebyshevInterval.lean`) and Dirichlet's
theorem (`Nat.forall_exists_prime_gt_and_modEq`), we prove:
1. Every reflection-invariant predicate on `(M, ∞)` has global period `2`.
2. `G_{>M}` is connected for every `M : ℕ`.
3. For any finite set `S` and distinct positive integers `x, y ∉ S`, there is a
   simple (duplicate-free) prime-sum path from `x` to `y` avoiding `S`.
-/

namespace JSP000385

/-- Adjacency in the prime-sum graph restricted to integers strictly greater than `M`. -/
def PrimeSumAdj (M x y : ℕ) : Prop :=
  M < x ∧ M < y ∧ x ≠ y ∧ (x + y).Prime

/-- Reachability in the prime-sum graph restricted to `{x | M < x}`. -/
def PrimeSumReach (M : ℕ) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (PrimeSumAdj M)

lemma primeSumAdj_symm {M x y : ℕ} (h : PrimeSumAdj M x y) : PrimeSumAdj M y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Nat.add_comm]; exact h.2.2.2⟩

lemma primeSumReach_symm {M x y : ℕ} (h : PrimeSumReach M x y) : PrimeSumReach M y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (primeSumAdj_symm hab) ih

lemma primeSumAdj_sub_of_prime {M p x : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hx : M < x) (hxp : x + M < p) : PrimeSumAdj M x (p - x) := by
  refine ⟨hx, by omega, ?_, ?_⟩
  · intro heq
    have h2x : 2 * x = p := by omega
    have hdvd : 2 ∣ p := ⟨x, by omega⟩
    have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    omega
  · have : x + (p - x) = p := by omega
    rwa [this]

/-- `d` is a global period of `f` on `{x | M < x}`. -/
def IsGlobalPeriod (M : ℕ) (f : ℕ → Prop) (d : ℕ) : Prop :=
  ∀ x : ℕ, M < x → (f x ↔ f (x + d))

/-- Reflection invariance across all odd primes. -/
def ReflectionInvariant (M : ℕ) (f : ℕ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ x : ℕ, M < x → x + M < p → (f x ↔ f (p - x))

lemma globalPeriod_of_close_primes {M N₀ : ℕ}
    (h43 : ∀ n, N₀ ≤ n → ∃ p, p.Prime ∧ n < p ∧ 3 * p < 4 * n)
    {f : ℕ → Prop} (hf : ReflectionInvariant M f)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_big : 20 * (M + N₀ + 1) ≤ p) (hpq : p < q) (hclose : 3 * q < 4 * p) :
    IsGlobalPeriod M f (q - p) := by
  intro x hx
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hsmall : x + M < p
    · have hp2 : 2 < p := by omega
      have hq2 : 2 < q := by omega
      have h1 : f x ↔ f (p - x) := hf p hp hp2 x hx hsmall
      have hpx_gt : M < p - x := by omega
      have hpx_lt : (p - x) + M < q := by omega
      have h2 : f (p - x) ↔ f (q - (p - x)) := hf q hq hq2 (p - x) hpx_gt hpx_lt
      have heq : q - (p - x) = x + (q - p) := by omega
      rw [heq] at h2
      exact h1.trans h2
    · let n : ℕ := x + (q - p) + M
      have hn_ge : N₀ ≤ n := by omega
      obtain ⟨r, hr, hnr, hr43⟩ := h43 n hn_ge
      have hr2 : 2 < r := by omega
      let u : ℕ := r - (x + (q - p))
      have hu_gt : M < u := by omega
      have hu_lt : u < x := by omega
      have hrx : r - x = u + (q - p) := by omega
      have h1 : f x ↔ f (r - x) := hf r hr hr2 x hx (by omega)
      have h2 : f (x + (q - p)) ↔ f u := hf r hr hr2 (x + (q - p)) (by omega) (by omega)
      have h3 : f u ↔ f (u + (q - p)) := ih u hu_lt hu_gt
      rw [← hrx] at h3
      exact h1.trans (h3.symm.trans h2.symm)

lemma isGlobalPeriod_mul {M : ℕ} {f : ℕ → Prop} {d : ℕ}
    (hd : IsGlobalPeriod M f d) (k : ℕ) : IsGlobalPeriod M f (k * d) := by
  induction k with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x hx
    have h1 := ih x hx
    have h2 := hd (x + k * d) (by omega)
    have heq : x + k * d + d = x + (k + 1) * d := by ring
    rw [heq] at h2
    exact h1.trans h2

lemma isGlobalPeriod_mod {M : ℕ} {f : ℕ → Prop} {d g : ℕ}
    (hd : IsGlobalPeriod M f d) (hg : IsGlobalPeriod M f g) :
    IsGlobalPeriod M f (d % g) := by
  intro x hx
  have h1 : f (x + d % g) ↔ f (x + d % g + (d / g) * g) :=
    isGlobalPeriod_mul hg (d / g) (x + d % g) (by omega)
  have heq : x + d % g + (d / g) * g = x + d := by
    have hdiv := Nat.div_add_mod d g
    linarith
  rw [heq] at h1
  exact (hd x hx).trans h1.symm

lemma globalPeriod_two {M : ℕ} {f : ℕ → Prop} (hf : ReflectionInvariant M f) :
    IsGlobalPeriod M f 2 := by
  obtain ⟨N₀, h43⟩ := exists_prime_in_four_thirds
  let P₀ : ℕ := 20 * (M + N₀ + 1)
  have hex : ∃ d : ℕ, 0 < d ∧ IsGlobalPeriod M f d := by
    obtain ⟨p, hp, hPp, _⟩ := h43 P₀ (by omega)
    obtain ⟨q, hq, hpq, hq43⟩ := h43 p (by omega)
    exact ⟨q - p, by omega, globalPeriod_of_close_primes h43 hf hp hq (by omega) hpq hq43⟩
  classical
  let g : ℕ := Nat.find hex
  have hg_pos : 0 < g := (Nat.find_spec hex).1
  have hg_per : IsGlobalPeriod M f g := (Nat.find_spec hex).2
  have hg_dvd : ∀ d, IsGlobalPeriod M f d → g ∣ d := by
    intro d hd
    have hmod := isGlobalPeriod_mod hd hg_per
    by_contra hndvd
    have hrem_pos : 0 < d % g := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : d % g < g := Nat.mod_lt d hg_pos
    exact Nat.find_min hex hrem_lt ⟨hrem_pos, hmod⟩
  -- Pick a base prime `p₀ > P₀` and prove every prime `p ≥ p₀` is congruent to `p₀` mod `g`.
  obtain ⟨p₀, hp₀, hPp₀, _⟩ := h43 P₀ (by omega)
  have hmod_all : ∀ p : ℕ, p.Prime → p₀ ≤ p → p ≡ p₀ [MOD g] := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · rfl
      · let S := (Finset.Icc p₀ (p - 1)).filter Nat.Prime
        have hS_ne : S.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hp₀⟩⟩
        let q := S.max' hS_ne
        have hq_mem : q ∈ S := Finset.max'_mem S hS_ne
        have hq_prime : q.Prime := (Finset.mem_filter.mp hq_mem).2
        have hq_ge : p₀ ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).1
        have hq_lt : q < p := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
          omega
        obtain ⟨r, hr, hqr, hr43⟩ := h43 q (by omega)
        have hpr : p ≤ r := by
          by_contra hlt'
          push Not at hlt'
          have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr⟩
          have hr_le : r ≤ q := Finset.le_max' S r hr_mem
          omega
        have hp43 : 3 * p < 4 * q := by omega
        have hper_pq : IsGlobalPeriod M f (p - q) :=
          globalPeriod_of_close_primes h43 hf hq_prime hp (by omega) hq_lt hp43
        have hdvd_pq : g ∣ (p - q) := hg_dvd (p - q) hper_pq
        have hmod_pq : p ≡ q [MOD g] := by
          obtain ⟨k, hk⟩ := hdvd_pq
          change p % g = q % g
          have : p = q + g * k := by omega
          rw [this, Nat.add_mul_mod_self_left]
        exact hmod_pq.trans (ih q hq_lt hq_prime hq_ge)
  -- Rule out `3 ≤ g` using Dirichlet's theorem on `1` and `g - 1` mod `g`.
  have hg_le2 : g ≤ 2 := by
    by_contra h3
    push Not at h3
    have hg0 : g ≠ 0 := by omega
    have hcop1 : Nat.Coprime 1 g := Nat.coprime_one_left g
    have hcop2 : Nat.Coprime (g - 1) g := by
      have h1 : g = (g - 1) + 1 := by omega
      conv_rhs => rw [h1]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (g - 1))
    obtain ⟨r₁, hr₁_gt, hr₁_p, hr₁_mod⟩ := Nat.forall_exists_prime_gt_and_modEq p₀ hg0 hcop1
    obtain ⟨r₂, hr₂_gt, hr₂_p, hr₂_mod⟩ := Nat.forall_exists_prime_gt_and_modEq p₀ hg0 hcop2
    have h1 : r₁ ≡ p₀ [MOD g] := hmod_all r₁ hr₁_p hr₁_gt.le
    have h2 : r₂ ≡ p₀ [MOD g] := hmod_all r₂ hr₂_p hr₂_gt.le
    have h12 : 1 ≡ g - 1 [MOD g] := (hr₁_mod.symm.trans h1).trans (h2.symm.trans hr₂_mod)
    change 1 % g = (g - 1) % g at h12
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h12
    omega
  -- Hence `g = 1` or `g = 2`, so `2` is a global period.
  have h12 : g = 1 ∨ g = 2 := by omega
  rcases h12 with h1 | h2
  · rw [h1] at hg_per
    have := isGlobalPeriod_mul hg_per 2
    simpa using this
  · rwa [h2] at hg_per

/-- For every `M : ℕ`, the prime-sum graph on `{x | M < x}` is connected. -/
theorem primeSumReach_connected (M x y : ℕ) (hx : M < x) (hy : M < y) :
    PrimeSumReach M x y := by
  let f : ℕ → Prop := PrimeSumReach M x
  have hf : ReflectionInvariant M f := by
    intro p hp hp2 z hz hzp
    have hadj : PrimeSumAdj M z (p - z) := primeSumAdj_sub_of_prime hp hp2 hz hzp
    constructor
    · intro hxz
      exact Relation.ReflTransGen.tail hxz hadj
    · intro hxpz
      exact Relation.ReflTransGen.tail hxpz (primeSumAdj_symm hadj)
  have hper2 : IsGlobalPeriod M f 2 := globalPeriod_two hf
  have hsame_parity : ∀ u v : ℕ, M < u → M < v → u % 2 = v % 2 → (f u ↔ f v) := by
    intro u v hu hv hpar
    rcases le_total u v with huv | hvu
    · have hk : v = u + ((v - u) / 2) * 2 := by omega
      rw [hk]
      exact isGlobalPeriod_mul hper2 ((v - u) / 2) u hu
    · have hk : u = v + ((u - v) / 2) * 2 := by omega
      rw [hk]
      exact (isGlobalPeriod_mul hper2 ((u - v) / 2) v hv).symm
  -- Also connect `x` to `p - x` (opposite parity!) via a large prime `p`.
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (x + y + 2 * M + 4)
  have hp2 : 2 < p := by omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hpx_gt : M < p - x := by omega
  have hfx : f x := Relation.ReflTransGen.refl
  have hfpx : f (p - x) := (hf p hp hp2 x hx (by omega)).mp hfx
  by_cases hpar : x % 2 = y % 2
  · exact (hsame_parity x y hx hy hpar).mp hfx
  · have hpar' : (p - x) % 2 = y % 2 := by omega
    exact (hsame_parity (p - x) y hpx_gt hy hpar').mp hfpx

/-! ### Extracting simple (duplicate-free) paths avoiding a finite set -/

/-- A valid prime-sum walk (not yet required to be duplicate-free). -/
def IsPrimeSumWalk (M : ℕ) (L : List ℕ) : Prop :=
  L ≠ [] ∧
  (∀ x ∈ L, M < x) ∧
  (∀ i : ℕ, ∀ hi : i + 1 < L.length, (L[i]'(by omega) + L[i + 1]).Prime)

lemma walk_of_primeSumReach {M x y : ℕ} (hx : M < x) (h : PrimeSumReach M x y) :
    ∃ L : List ℕ, IsPrimeSumWalk M L ∧ L.head? = some x ∧ L.getLast? = some y := by
  induction h with
  | refl =>
    refine ⟨[x], ⟨by simp, by simp [hx], ?_⟩, rfl, rfl⟩
    intro i hi
    simp at hi
  | @tail b c _ hbc ih =>
    obtain ⟨L, ⟨hne, hgt, hadj⟩, hhead, hlast⟩ := ih
    refine ⟨L ++ [c], ⟨by simp, ?_, ?_⟩, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hgt z hz
      · exact hbc.2.1
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hiL : i + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hiL]
        exact hadj i hiL
      · have hi_eq : i = L.length - 1 := by omega
        have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
        have hlast_eq : L[i]'(by omega) = b := by
          have hgl := List.getLast?_eq_some_iff.mp hlast
          obtain ⟨init, hinit⟩ := hgl
          have hlen : L.length = init.length + 1 := by rw [hinit]; simp
          have h1 : L[i]'(by omega) = (init ++ [b])[init.length]'(by simp) := by
            congr 1; omega
          rw [h1]
          simp
        rw [List.getElem_append_left (by omega), hlast_eq]
        have hright : (L ++ [c])[i + 1]'(by simp; omega) = c := by
          rw [List.getElem_append_right (by omega)]
          have : i + 1 - L.length = 0 := by omega
          simp [this]
        rw [hright]
        exact hbc.2.2.2
    · rw [List.head?_append_of_ne_nil _ hne, hhead]
    · simp

/-- Loop-erasure: any prime-sum walk can be shortened to a duplicate-free prime-sum walk
with the same endpoints. -/
lemma simple_walk_of_walk {M : ℕ} {L : List ℕ} (hW : IsPrimeSumWalk M L) :
    ∃ L' : List ℕ, IsPrimeSumWalk M L' ∧ L'.Nodup ∧
      L'.head? = L.head? ∧ L'.getLast? = L.getLast? := by
  generalize hlen : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases hnd : L.Nodup
    · exact ⟨L, hW, hnd, rfl, rfl⟩
    · -- Find indices `i < j < L.length` with `L[i] = L[j]`.
      have hdup : ∃ i j : ℕ, ∃ hi : i < L.length, ∃ hj : j < L.length,
          i < j ∧ L[i] = L[j] := by
        rw [List.nodup_iff_injective_getElem] at hnd
        unfold Function.Injective at hnd
        push Not at hnd
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnd
        have hij : i ≠ j := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact ⟨i, j, hi, hj, hlt, heq⟩
        · exact ⟨j, i, hj, hi, hgt, heq.symm⟩
      obtain ⟨i, j, hi, hj, hij, heq⟩ := hdup
      -- Shortcut: `L' = L.take i ++ L.drop j`
      let L' := L.take i ++ L.drop j
      have hL'_len : L'.length < n := by
        simp only [L', List.length_append, List.length_take, List.length_drop]
        omega
      have hdrop_ne : L.drop j ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp at this
        omega
      have hL'_ne : L' ≠ [] := by
        intro h0
        simp only [L', List.append_eq_nil_iff] at h0
        exact hdrop_ne h0.2
      have hL'_gt : ∀ z ∈ L', M < z := by
        intro z hz
        simp only [L', List.mem_append] at hz
        rcases hz with hz | hz
        · exact hW.2.1 z (List.mem_of_mem_take hz)
        · exact hW.2.1 z (List.mem_of_mem_drop hz)
      have hL'_adj : ∀ k : ℕ, ∀ hk : k + 1 < L'.length,
          (L'[k]'(by omega) + L'[k + 1]).Prime := by
        intro k hk
        have htake_len : (L.take i).length = i := List.length_take_of_le (by omega)
        simp only [L', List.length_append, htake_len, List.length_drop] at hk
        by_cases hk1 : k + 1 < i
        · have h1 : L'[k]'(by simp [L', htake_len]; omega) = L[k]'(by omega) := by
            simp only [L']
            rw [List.getElem_append_left (by omega), List.getElem_take]
          have h2 : L'[k + 1]'(by simp [L', htake_len]; omega) = L[k + 1]'(by omega) := by
            simp only [L']
            rw [List.getElem_append_left (by omega), List.getElem_take]
          rw [h1, h2]
          exact hW.2.2 k (by omega)
        · by_cases hk2 : k < i
          · -- Boundary step: `k = i - 1`, `L'[k] = L[i - 1]`, `L'[k + 1] = L[j] = L[i]`.
            have hki : k + 1 = i := by omega
            have h1 : L'[k]'(by simp [L', htake_len]; omega) = L[k]'(by omega) := by
              simp only [L']
              rw [List.getElem_append_left (by omega), List.getElem_take]
            have h2 : L'[k + 1]'(by simp [L', htake_len]; omega) = L[i]'hi := by
              simp only [L']
              rw [List.getElem_append_right (by omega), List.getElem_drop]
              have : j + (k + 1 - (L.take i).length) = j := by omega
              simp only [this, heq]
            rw [h1, h2]
            have := hW.2.2 k (by omega)
            simpa [hki] using this
          · -- Inside `L.drop j`:
            have h1 : L'[k]'(by simp [L', htake_len]; omega) = L[j + (k - i)]'(by omega) := by
              simp only [L']
              rw [List.getElem_append_right (by omega), List.getElem_drop]
              congr 1; omega
            have h2 : L'[k + 1]'(by simp [L', htake_len]; omega) = L[j + (k - i) + 1]'(by omega) := by
              simp only [L']
              rw [List.getElem_append_right (by omega), List.getElem_drop]
              congr 1; omega
            rw [h1, h2]
            exact hW.2.2 (j + (k - i)) (by omega)
      have hL'_head : L'.head? = L.head? := by
        by_cases hi0 : i = 0
        · subst hi0
          simp only [L', List.take_zero, List.nil_append]
          rw [List.head?_eq_getElem?, List.head?_eq_getElem?]
          rw [List.getElem?_drop, Nat.add_zero]
          rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi, heq]
        · have htake_ne : L.take i ≠ [] := by
            intro h0
            have := congrArg List.length h0
            simp only [List.length_take, List.length_nil] at this
            omega
          simp only [L']
          rw [List.head?_append_of_ne_nil _ htake_ne]
          rw [List.head?_eq_getElem?, List.head?_eq_getElem?]
          rw [List.getElem?_take_of_lt (by omega)]
      have hL'_last : L'.getLast? = L.getLast? := by
        simp only [L']
        rw [List.getLast?_append_of_ne_nil _ hdrop_ne]
        rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?]
        rw [List.length_drop, List.getElem?_drop]
        congr 1
        omega
      obtain ⟨L'', hW'', hnd'', hh'', hl''⟩ := ih L'.length hL'_len ⟨hL'_ne, hL'_gt, hL'_adj⟩ rfl
      exact ⟨L'', hW'', hnd'', hh''.trans hL'_head, hl''.trans hL'_last⟩

/-- Given any finite set `S` and distinct positive integers `x, y ∉ S`, there is a
duplicate-free prime-sum path from `x` to `y` whose vertices are all positive and
disjoint from `S`. -/
theorem exists_simple_primeSum_path_avoiding (S : Finset ℕ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (hxS : x ∉ S) (hyS : y ∉ S) :
    ∃ L : List ℕ,
      L ≠ [] ∧
      L.Nodup ∧
      L.head? = some x ∧
      L.getLast? = some y ∧
      (∀ z ∈ L, 0 < z ∧ z ∉ S) ∧
      (∀ i : ℕ, ∀ hi : i + 1 < L.length, (L[i]'(by omega) + L[i + 1]).Prime) := by
  let M : ℕ := (S ∪ {x, y}).sup id + 1
  have hS_le : ∀ s ∈ S, s < M := by
    intro s hs
    have hle : s ≤ (S ∪ {x, y}).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_left _ hs)
    omega
  have hx_lt : x < M := by
    have hle : x ≤ (S ∪ {x, y}).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_right _ (by simp))
    omega
  have hy_lt : y < M := by
    have hle : y ≤ (S ∪ {x, y}).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_right _ (by simp))
    omega
  -- Pick `x' > M` adjacent to `x`, and `y' > M` adjacent to `y` with `x' ≠ y'`.
  obtain ⟨p₁, hp₁_ge, hp₁⟩ := Nat.exists_infinite_primes (M + x + 2)
  let x' : ℕ := p₁ - x
  have hx'_gt : M < x' := by omega
  have hxx' : (x + x').Prime := by
    have : x + x' = p₁ := by omega
    rwa [this]
  obtain ⟨p₂, hp₂_ge, hp₂⟩ := Nat.exists_infinite_primes (M + y + x' + 2)
  let y' : ℕ := p₂ - y
  have hy'_gt : M < y' := by omega
  have hy'y : (y' + y).Prime := by
    have : y' + y = p₂ := by omega
    rwa [this]
  -- Connect `x'` to `y'` in `G_{>M}` and erase loops.
  have hreach : PrimeSumReach M x' y' := primeSumReach_connected M x' y' hx'_gt hy'_gt
  obtain ⟨W₀, hW₀, hW₀_h, hW₀_l⟩ := walk_of_primeSumReach hx'_gt hreach
  obtain ⟨W, hW, hW_nd, hW_h, hW_l⟩ := simple_walk_of_walk hW₀
  rw [hW₀_h] at hW_h
  rw [hW₀_l] at hW_l
  -- Form `L = x :: (W ++ [y])`.
  let L : List ℕ := x :: (W ++ [y])
  have hx_notW : x ∉ W := fun h => by have := hW.2.1 x h; omega
  have hy_notW : y ∉ W := fun h => by have := hW.2.1 y h; omega
  have hL_nd : L.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp [hx_notW, hxy]
    · rw [List.nodup_append]
      refine ⟨hW_nd, List.nodup_singleton y, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun heq => hy_notW (heq ▸ ha)
  have hL_mem : ∀ z ∈ L, 0 < z ∧ z ∉ S := by
    intro z hz
    simp only [L, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hzW | rfl
    · exact ⟨hx, hxS⟩
    · have hzM := hW.2.1 z hzW
      exact ⟨by omega, fun hzS => by have := hS_le z hzS; omega⟩
    · exact ⟨hy, hyS⟩
  have hL_len : L.length = W.length + 2 := by
    simp [L]
  have hL_adj : ∀ i : ℕ, ∀ hi : i + 1 < L.length, (L[i]'(by omega) + L[i + 1]).Prime := by
    intro i hi
    rw [hL_len] at hi
    cases i with
    | zero =>
      -- `L[0] = x`, `L[1] = W[0] = x'`
      have hW_pos : 0 < W.length := List.length_pos_of_ne_nil hW.1
      have hW0 : W[0]'hW_pos = x' := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hW_pos] at hW_h
        exact Option.some.inj hW_h
      have h1 : L[0]'(by rw [hL_len]; omega) = x := rfl
      have h2 : L[1]'(by rw [hL_len]; omega) = x' := by
        simp only [L, List.getElem_cons_succ]
        rw [List.getElem_append_left hW_pos, hW0]
      rw [h1, h2]
      exact hxx'
    | succ j =>
      -- `L[j + 1] = (W ++ [y])[j]`, `L[j + 2] = (W ++ [y])[j + 1]`
      by_cases hj : j + 1 < W.length
      · have h1 : L[j + 1]'(by rw [hL_len]; omega) = W[j]'(by omega) := by
          simp only [L, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
        have h2 : L[j + 2]'(by rw [hL_len]; omega) = W[j + 1]'hj := by
          simp only [L, List.getElem_cons_succ]
          rw [List.getElem_append_left hj]
        rw [h1, h2]
        exact hW.2.2 j hj
      · have hj_eq : j = W.length - 1 := by omega
        have hW_pos : 0 < W.length := List.length_pos_of_ne_nil hW.1
        have hWlast : W[j]'(by omega) = y' := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : W.length - 1 < W.length)] at hW_l
          have := Option.some.inj hW_l
          simpa [hj_eq] using this
        have h1 : L[j + 1]'(by rw [hL_len]; omega) = y' := by
          simp only [L, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega), hWlast]
        have h2 : L[j + 2]'(by rw [hL_len]; omega) = y := by
          simp only [L, List.getElem_cons_succ]
          rw [List.getElem_append_right (by omega)]
          have : j + 1 - W.length = 0 := by omega
          simp [this]
        rw [h1, h2]
        exact hy'y
  refine ⟨L, by simp [L], hL_nd, rfl, ?_, hL_mem, hL_adj⟩
  simp [L, List.getLast?_cons]

end JSP000385
