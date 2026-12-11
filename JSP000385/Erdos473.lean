import Mathlib.Data.PNat.Defs
import JSP000385.PrimeSumGraph

/-!
# Erdős Problem #473: Prime-Sum Permutation of the Positive Integers

We construct an explicit increasing sequence of duplicate-free finite prime-sum
paths (`RayStage`) whose limit is a bijection `a : ℕ ≃ ℕ+` satisfying
`∀ n : ℕ, ((a n : ℕ) + (a (n + 1) : ℕ)).Prime`.
-/

namespace JSP000385

/-- A finite prefix of our spanning one-way ray in the prime-sum graph on `ℕ+`. -/
structure RayStage where
  list : List ℕ
  ne_nil : list ≠ []
  nodup : list.Nodup
  pos : ∀ z ∈ list, 0 < z
  adj : ∀ i : ℕ, ∀ hi : i + 1 < list.length, (list[i]'(by omega) + list[i + 1]).Prime

lemma exists_pos_not_mem (L : List ℕ) : ∃ y : ℕ, 0 < y ∧ y ∉ L := by
  let B : ℕ := L.toFinset.sup id + 1
  refine ⟨B, by omega, fun hmem => ?_⟩
  have hle : B ≤ L.toFinset.sup id :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem)
  omega

/-- The smallest positive integer not yet appearing in `st.list`. -/
noncomputable def nextTarget (st : RayStage) : ℕ :=
  @Nat.find (fun y => 0 < y ∧ y ∉ st.list) (Classical.decPred _) (exists_pos_not_mem st.list)

lemma nextTarget_pos (st : RayStage) : 0 < nextTarget st :=
  (@Nat.find_spec (fun y => 0 < y ∧ y ∉ st.list) (Classical.decPred _) (exists_pos_not_mem st.list)).1

lemma nextTarget_not_mem (st : RayStage) : nextTarget st ∉ st.list :=
  (@Nat.find_spec (fun y => 0 < y ∧ y ∉ st.list) (Classical.decPred _) (exists_pos_not_mem st.list)).2

lemma nextTarget_le {st : RayStage} {y : ℕ} (hy : 0 < y) (hnot : y ∉ st.list) :
    nextTarget st ≤ y :=
  @Nat.find_min' (fun y => 0 < y ∧ y ∉ st.list) (Classical.decPred _) (exists_pos_not_mem st.list) _ ⟨hy, hnot⟩

lemma exists_nextPath (st : RayStage) :
    ∃ P : List ℕ,
      P ≠ [] ∧
      P.Nodup ∧
      P.head? = some (st.list.getLast st.ne_nil) ∧
      P.getLast? = some (nextTarget st) ∧
      (∀ z ∈ P, 0 < z ∧ z ∉ st.list.dropLast.toFinset) ∧
      (∀ i : ℕ, ∀ hi : i + 1 < P.length, (P[i]'(by omega) + P[i + 1]).Prime) := by
  have hx_mem : st.list.getLast st.ne_nil ∈ st.list := List.getLast_mem st.ne_nil
  have hx_pos : 0 < st.list.getLast st.ne_nil := st.pos _ hx_mem
  have hy_pos : 0 < nextTarget st := nextTarget_pos st
  have hy_not_mem : nextTarget st ∉ st.list := nextTarget_not_mem st
  have hxy : st.list.getLast st.ne_nil ≠ nextTarget st := fun heq => hy_not_mem (heq ▸ hx_mem)
  have hsplit : st.list.dropLast ++ [st.list.getLast st.ne_nil] = st.list :=
    List.dropLast_append_getLast st.ne_nil
  have hxS : st.list.getLast st.ne_nil ∉ st.list.dropLast.toFinset := by
    intro hxS'
    have hx_init : st.list.getLast st.ne_nil ∈ st.list.dropLast := List.mem_toFinset.mp hxS'
    have hnd := st.nodup
    rw [← hsplit, List.nodup_append] at hnd
    exact hnd.2.2 _ hx_init _ (by simp) rfl
  have hyS : nextTarget st ∉ st.list.dropLast.toFinset := by
    intro hyS'
    have hy_init : nextTarget st ∈ st.list.dropLast := List.mem_toFinset.mp hyS'
    apply hy_not_mem
    rw [← hsplit]
    exact List.mem_append_left _ hy_init
  exact exists_simple_primeSum_path_avoiding st.list.dropLast.toFinset hx_pos hy_pos hxy hxS hyS

/-- Chosen simple prime-sum path from the last vertex of `st` to `nextTarget st`
avoiding `st.list.dropLast`. -/
noncomputable def nextPath (st : RayStage) : List ℕ :=
  Classical.choose (exists_nextPath st)

lemma nextPath_spec (st : RayStage) :
    (nextPath st) ≠ [] ∧
    (nextPath st).Nodup ∧
    (nextPath st).head? = some (st.list.getLast st.ne_nil) ∧
    (nextPath st).getLast? = some (nextTarget st) ∧
    (∀ z ∈ nextPath st, 0 < z ∧ z ∉ st.list.dropLast.toFinset) ∧
    (∀ i : ℕ, ∀ hi : i + 1 < (nextPath st).length,
      ((nextPath st)[i]'(by omega) + (nextPath st)[i + 1]).Prime) :=
  Classical.choose_spec (exists_nextPath st)

lemma nextPath_cons (st : RayStage) :
    st.list.getLast st.ne_nil :: (nextPath st).tail = nextPath st := by
  have hP := nextPath_spec st
  cases hPeq : nextPath st with
  | nil => exact (hP.1 hPeq).elim
  | cons a t =>
    have hh := hP.2.2.1
    simp only [hPeq, List.head?_cons, Option.some.injEq] at hh
    subst hh
    rfl

/-- Extend a `RayStage` to include `nextTarget st`. -/
noncomputable def extendStage (st : RayStage) : RayStage where
  list := st.list.dropLast ++ nextPath st
  ne_nil := by
    intro h0
    rw [List.append_eq_nil_iff] at h0
    exact (nextPath_spec st).1 h0.2
  nodup := by
    rw [List.nodup_append]
    have hsplit : st.list.dropLast ++ [st.list.getLast st.ne_nil] = st.list :=
      List.dropLast_append_getLast st.ne_nil
    have hinit_nd : st.list.dropLast.Nodup := by
      have hnd := st.nodup
      rw [← hsplit, List.nodup_append] at hnd
      exact hnd.1
    refine ⟨hinit_nd, (nextPath_spec st).2.1, ?_⟩
    intro a ha b hb hab
    subst hab
    exact ((nextPath_spec st).2.2.2.2.1 a hb).2 (List.mem_toFinset.mpr ha)
  pos := by
    intro z hz
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · have hsplit : st.list.dropLast ++ [st.list.getLast st.ne_nil] = st.list :=
        List.dropLast_append_getLast st.ne_nil
      exact st.pos z (by rw [← hsplit]; exact List.mem_append_left _ hz)
    · exact ((nextPath_spec st).2.2.2.2.1 z hz).1
  adj := by
    intro i hi
    have hsplit : st.list.dropLast ++ [st.list.getLast st.ne_nil] = st.list :=
      List.dropLast_append_getLast st.ne_nil
    have hnew_eq : st.list.dropLast ++ nextPath st = st.list ++ (nextPath st).tail := by
      calc st.list.dropLast ++ nextPath st
          = st.list.dropLast ++ (st.list.getLast st.ne_nil :: (nextPath st).tail) := by
            rw [nextPath_cons st]
        _ = (st.list.dropLast ++ [st.list.getLast st.ne_nil]) ++ (nextPath st).tail := by
            simp [List.append_assoc]
        _ = st.list ++ (nextPath st).tail := by rw [hsplit]
    by_cases hi1 : i + 1 < st.list.length
    · have h1 : (st.list.dropLast ++ nextPath st)[i]'(by omega) = st.list[i]'(by omega) := by
        simp only [hnew_eq]
        rw [List.getElem_append_left (by omega)]
      have h2 : (st.list.dropLast ++ nextPath st)[i + 1]'hi = st.list[i + 1]'hi1 := by
        simp only [hnew_eq]
        rw [List.getElem_append_left hi1]
      rw [h1, h2]
      exact st.adj i hi1
    · have hinit_len : st.list.dropLast.length + 1 = st.list.length := by
        have := congrArg List.length hsplit
        simp only [List.length_append, List.length_singleton] at this
        exact this
      have hi_ge : st.list.dropLast.length ≤ i := by omega
      have hlen_new : (st.list.dropLast ++ nextPath st).length =
          st.list.dropLast.length + (nextPath st).length := List.length_append
      have h1 : (st.list.dropLast ++ nextPath st)[i]'(by omega) =
          (nextPath st)[i - st.list.dropLast.length]'(by omega) := by
        rw [List.getElem_append_right hi_ge]
      have h2 : (st.list.dropLast ++ nextPath st)[i + 1]'hi =
          (nextPath st)[i - st.list.dropLast.length + 1]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1
        omega
      rw [h1, h2]
      exact (nextPath_spec st).2.2.2.2.2 (i - st.list.dropLast.length) (by omega)

lemma extendStage_prefix (st : RayStage) : st.list <+: (extendStage st).list := by
  refine ⟨(nextPath st).tail, ?_⟩
  change st.list ++ (nextPath st).tail = st.list.dropLast ++ nextPath st
  have hsplit : st.list.dropLast ++ [st.list.getLast st.ne_nil] = st.list :=
    List.dropLast_append_getLast st.ne_nil
  calc st.list ++ (nextPath st).tail
      = (st.list.dropLast ++ [st.list.getLast st.ne_nil]) ++ (nextPath st).tail := by rw [hsplit]
    _ = st.list.dropLast ++ (st.list.getLast st.ne_nil :: (nextPath st).tail) := by
        simp [List.append_assoc]
    _ = st.list.dropLast ++ nextPath st := by rw [nextPath_cons st]

lemma extendStage_mem_nextTarget (st : RayStage) :
    nextTarget st ∈ (extendStage st).list := by
  change nextTarget st ∈ st.list.dropLast ++ nextPath st
  exact List.mem_append_right _ (List.mem_of_getLast? (nextPath_spec st).2.2.2.1)

lemma extendStage_length_gt (st : RayStage) : st.list.length < (extendStage st).list.length := by
  obtain ⟨t, ht⟩ := extendStage_prefix st
  have hmem := extendStage_mem_nextTarget st
  have hnotmem := nextTarget_not_mem st
  rw [← ht] at hmem ⊢
  have ht_ne : t ≠ [] := by
    intro h0
    subst h0
    simp only [List.append_nil] at hmem
    exact hnotmem hmem
  have ht_pos : 0 < t.length := List.length_pos_of_ne_nil ht_ne
  simp only [List.length_append]
  omega

/-- Initial stage `[1]`. -/
def initialStage : RayStage where
  list := [1]
  ne_nil := by simp
  nodup := List.nodup_singleton 1
  pos := by simp
  adj := fun i hi => by simp at hi

/-- The `k`-th stage of the spanning ray construction. -/
noncomputable def rayStage : ℕ → RayStage
  | 0 => initialStage
  | k + 1 => extendStage (rayStage k)

lemma rayStage_length_ge (k : ℕ) : k + 1 ≤ (rayStage k).list.length := by
  induction k with
  | zero => simp [rayStage, initialStage]
  | succ k ih =>
    have hlt := extendStage_length_gt (rayStage k)
    change (rayStage k).list.length < (rayStage (k + 1)).list.length at hlt
    omega

lemma rayStage_prefix {k m : ℕ} (hkm : k ≤ m) :
    (rayStage k).list <+: (rayStage m).list := by
  induction hkm with
  | refl => exact List.prefix_rfl
  | @step m _ ih => exact ih.trans (extendStage_prefix (rayStage m))

lemma rayStage_getElem_eq {k m i : ℕ} (hkm : k ≤ m) (hi : i < (rayStage k).list.length) :
    (rayStage m).list[i]'(lt_of_lt_of_le hi (rayStage_prefix hkm).length_le) =
      (rayStage k).list[i]'hi := by
  obtain ⟨t, ht⟩ := rayStage_prefix hkm
  simp_rw [← ht]
  exact List.getElem_append_left hi

lemma rayStage_covers (k : ℕ) : ∀ n : ℕ, 1 ≤ n → n ≤ k + 1 → n ∈ (rayStage k).list := by
  induction k with
  | zero =>
    intro n hn1 hn2
    have hn : n = 1 := by omega
    subst hn
    simp [rayStage, initialStage]
  | succ k ih =>
    intro n hn1 hn2
    by_cases hle : n ≤ k + 1
    · exact (rayStage_prefix (Nat.le_succ k)).subset (ih n hn1 hle)
    · have hneq : n = k + 2 := by omega
      subst hneq
      by_cases hmem : k + 2 ∈ (rayStage k).list
      · exact (rayStage_prefix (Nat.le_succ k)).subset hmem
      · have hfind : nextTarget (rayStage k) = k + 2 := by
          apply le_antisymm
          · exact nextTarget_le (by omega) hmem
          · by_contra hlt
            push Not at hlt
            exact nextTarget_not_mem (rayStage k) (ih _ (nextTarget_pos (rayStage k)) (by omega))
        rw [← hfind]
        exact extendStage_mem_nextTarget (rayStage k)

/-- The `n`-th term of the prime-sum permutation of `ℕ+`. -/
noncomputable def rayVal (n : ℕ) : ℕ+ :=
  ⟨(rayStage n).list[n]'(by have := rayStage_length_ge n; omega),
   (rayStage n).pos _ (List.getElem_mem _)⟩

lemma rayVal_eq_getElem {n m : ℕ} (hnm : n ≤ m) :
    (rayVal n : ℕ) = (rayStage m).list[n]'(by have := rayStage_length_ge m; omega) := by
  unfold rayVal
  exact (rayStage_getElem_eq hnm (by have := rayStage_length_ge n; omega)).symm

lemma rayVal_injective : Function.Injective rayVal := by
  intro i j hij
  let m := max i j
  have hi_lt : i < (rayStage m).list.length := by have := rayStage_length_ge m; omega
  have hj_lt : j < (rayStage m).list.length := by have := rayStage_length_ge m; omega
  have hi : (rayVal i : ℕ) = (rayStage m).list[i]'hi_lt :=
    rayVal_eq_getElem (le_max_left i j)
  have hj : (rayVal j : ℕ) = (rayStage m).list[j]'hj_lt :=
    rayVal_eq_getElem (le_max_right i j)
  have heq : (rayStage m).list[i]'hi_lt = (rayStage m).list[j]'hj_lt := by
    rw [← hi, ← hj, hij]
  have hfin : (⟨i, hi_lt⟩ : Fin (rayStage m).list.length) = ⟨j, hj_lt⟩ :=
    List.nodup_iff_injective_getElem.mp (rayStage m).nodup heq
  exact congrArg Fin.val hfin

lemma rayVal_surjective : Function.Surjective rayVal := by
  intro v
  have hmem : (v : ℕ) ∈ (rayStage (v : ℕ)).list :=
    rayStage_covers (v : ℕ) (v : ℕ) v.pos (by omega)
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  refine ⟨i, PNat.eq ?_⟩
  let m := max i (v : ℕ)
  have h1 : (rayVal i : ℕ) = (rayStage m).list[i]'(by have := rayStage_length_ge m; omega) :=
    rayVal_eq_getElem (le_max_left i (v : ℕ))
  have h2 : (rayStage m).list[i]'(by have := rayStage_length_ge m; omega) =
      (rayStage (v : ℕ)).list[i]'hi :=
    rayStage_getElem_eq (le_max_right i (v : ℕ)) hi
  rw [h1, h2, hget]

lemma rayVal_adj_prime (n : ℕ) : ((rayVal n : ℕ) + (rayVal (n + 1) : ℕ)).Prime := by
  have h1 : (rayVal n : ℕ) = (rayStage (n + 1)).list[n]'(by have := rayStage_length_ge (n + 1); omega) :=
    rayVal_eq_getElem (Nat.le_succ n)
  have h2 : (rayVal (n + 1) : ℕ) = (rayStage (n + 1)).list[n + 1]'(by have := rayStage_length_ge (n + 1); omega) :=
    rayVal_eq_getElem le_rfl
  rw [h1, h2]
  exact (rayStage (n + 1)).adj n (by have := rayStage_length_ge (n + 1); omega)

/-- **Erdős Problem #473 (JSP-000385)**: There exists a permutation `a : ℕ ≃ ℕ+` of the
positive integers such that every adjacent pair `a n + a (n + 1)` is prime. -/
theorem erdos_473 :
    ∃ a : ℕ ≃ ℕ+, ∀ n : ℕ, ((a n : ℕ) + (a (n + 1) : ℕ)).Prime :=
  ⟨Equiv.ofBijective rayVal ⟨rayVal_injective, rayVal_surjective⟩, rayVal_adj_prime⟩

end JSP000385
