/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 929 — Trivial Upper Bound `S k ≤ k + 1`

Proof of `Erdos929.erdos_929.variants.trivial_upper`: for every $k \in \mathbb{N}$,
$S(k) \le k + 1$, where $S(k)$ is the least $x$ such that the set of $n$ for which each of
$n + 1, \dots, n + k$ has a prime divisor $\le x$ has positive natural density.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

def HasPosDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : Prop :=
  ∃ α > 0, S.HasDensity α A

end Set

namespace Erdos929

/-- Each of the integers `n + 1, …, n + k` is divisible by some prime `≤ x`. -/
def AllHaveSmallPrimeFactor (x k n : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 k, ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ p ∣ n + i

/-- $S(k)$ is the least $x$ such that the set of $n$ for which each of $n+1, \ldots, n+k$ is
divisible by a prime $\leq x$ has positive density. -/
noncomputable def S (k : ℕ) : ℕ :=
  sInf {x : ℕ | {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity}

section Helpers

private lemma ncard_inter_Iio_periodic {T : Set ℕ} {P : ℕ} (hper : ∀ n, n + P ∈ T ↔ n ∈ T) :
    ∀ q : ℕ, (T ∩ Set.Iio (q * P)).ncard = q * (T ∩ Set.Iio P).ncard := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : T ∩ Set.Iio ((q + 1) * P) =
        (T ∩ Set.Iio (q * P)) ∪ (T ∩ Set.Ico (q * P) ((q + 1) * P)) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨hnT, hnlt⟩
        by_cases hq : n < q * P
        · exact Or.inl ⟨hnT, hq⟩
        · exact Or.inr ⟨hnT, Nat.le_of_not_lt hq, hnlt⟩
      · rintro (⟨hnT, hq⟩ | ⟨hnT, _, hnlt⟩)
        · exact ⟨hnT, lt_of_lt_of_le hq (Nat.mul_le_mul_right P (Nat.le_succ q))⟩
        · exact ⟨hnT, hnlt⟩
    have hdisj : Disjoint (T ∩ Set.Iio (q * P)) (T ∩ Set.Ico (q * P) ((q + 1) * P)) := by
      rw [Set.disjoint_left]
      intro n h1 h2
      have hlt : n < q * P := h1.2
      have hge : q * P ≤ n := h2.2.1
      omega
    have hper_mul : ∀ m n, n + m * P ∈ T ↔ n ∈ T := by
      intro m
      induction m with
      | zero => intro n; simp
      | succ m ihm =>
        intro n
        have h1 : n + (m + 1) * P = (n + m * P) + P := by ring
        rw [h1, hper, ihm]
    have himg : (fun x => x + q * P) '' (T ∩ Set.Iio P) =
        T ∩ Set.Ico (q * P) ((q + 1) * P) := by
      ext n
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
      constructor
      · rintro ⟨x, ⟨hxT, hxlt⟩, rfl⟩
        exact ⟨(hper_mul q x).mpr hxT, Nat.le_add_left _ _, by nlinarith⟩
      · rintro ⟨hnT, hge, hlt⟩
        refine ⟨n - q * P, ⟨?_, by rw [add_mul, one_mul] at hlt; omega⟩, by omega⟩
        rw [← hper_mul q (n - q * P), Nat.sub_add_cancel hge]
        exact hnT
    have hcard_block : (T ∩ Set.Ico (q * P) ((q + 1) * P)).ncard = (T ∩ Set.Iio P).ncard := by
      rw [← himg]
      exact Set.ncard_image_of_injective _ (add_left_injective (q * P))
    have hfin1 : (T ∩ Set.Iio (q * P)).Finite :=
      (Set.finite_Iio (q * P)).subset Set.inter_subset_right
    have hfin2 : (T ∩ Set.Ico (q * P) ((q + 1) * P)).Finite :=
      (Set.finite_Ico (q * P) ((q + 1) * P)).subset Set.inter_subset_right
    rw [hsplit, Set.ncard_union_eq hdisj hfin1 hfin2, ih, hcard_block, add_mul, one_mul]

private lemma hasPosDensity_of_periodic {T : Set ℕ} {P : ℕ} (hP : 0 < P)
    (hper : ∀ n, n + P ∈ T ↔ n ∈ T) (hnonempty : (T ∩ Set.Iio P).Nonempty) :
    T.HasPosDensity := by
  set c : ℕ := (T ∩ Set.Iio P).ncard
  have hc_pos : 0 < c := by
    have hfin : (T ∩ Set.Iio P).Finite := (Set.finite_Iio P).subset Set.inter_subset_right
    exact (Set.ncard_pos hfin).mpr hnonempty
  have hP_pos_r : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hc_pos_r : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  refine ⟨(c : ℝ) / (P : ℝ), div_pos hc_pos_r hP_pos_r, ?_⟩
  unfold Set.HasDensity Set.partialDensity
  have hlow_lim : Tendsto (fun b : ℕ => ((b : ℝ) - (P : ℝ)) / (P : ℝ) * (c : ℝ) / (b : ℝ))
      atTop (𝓝 ((c : ℝ) / (P : ℝ))) := by
    have hrew : ∀ᶠ b : ℕ in atTop,
        ((b : ℝ) - (P : ℝ)) / (P : ℝ) * (c : ℝ) / (b : ℝ) =
          (c : ℝ) / (P : ℝ) - (c : ℝ) / (b : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with b hb
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hP0 : (P : ℝ) ≠ 0 := ne_of_gt hP_pos_r
      field_simp [hb0, hP0]
    refine Filter.Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hzero : Tendsto (fun b : ℕ => (c : ℝ) / (b : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)
    simpa using tendsto_const_nhds.sub hzero
  have hhigh_lim : Tendsto (fun b : ℕ => ((b : ℝ) + (P : ℝ)) / (P : ℝ) * (c : ℝ) / (b : ℝ))
      atTop (𝓝 ((c : ℝ) / (P : ℝ))) := by
    have hrew : ∀ᶠ b : ℕ in atTop,
        ((b : ℝ) + (P : ℝ)) / (P : ℝ) * (c : ℝ) / (b : ℝ) =
          (c : ℝ) / (P : ℝ) + (c : ℝ) / (b : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with b hb
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hP0 : (P : ℝ) ≠ 0 := ne_of_gt hP_pos_r
      field_simp [hb0, hP0]
    refine Filter.Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hzero : Tendsto (fun b : ℕ => (c : ℝ) / (b : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)
    simpa using tendsto_const_nhds.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with b hb
    have hcard_univ : (Set.univ ∩ Set.Iio b).ncard = b := by
      rw [Set.univ_inter]
      simp
    rw [Set.inter_univ, hcard_univ]
    have hq_le : b / P * P ≤ b := Nat.div_mul_le_self b P
    have hsub : T ∩ Set.Iio (b / P * P) ⊆ T ∩ Set.Iio b :=
      Set.inter_subset_inter_right T (Set.Iio_subset_Iio hq_le)
    have hfin : (T ∩ Set.Iio b).Finite := (Set.finite_Iio b).subset Set.inter_subset_right
    have hcard_ge : b / P * c ≤ (T ∩ Set.Iio b).ncard := by
      rw [← ncard_inter_Iio_periodic hper (b / P)]
      exact Set.ncard_le_ncard hsub hfin
    have hdiv_ge : ((b : ℝ) - (P : ℝ)) / (P : ℝ) ≤ (b / P : ℕ) := by
      have hmod : b < (b / P + 1) * P := by
        have h1 := Nat.div_add_mod b P
        have h2 := Nat.mod_lt b hP
        nlinarith
      have hmod_r : (b : ℝ) < ((b / P : ℕ) + 1) * (P : ℝ) := by exact_mod_cast hmod
      rw [div_le_iff₀ hP_pos_r]
      linarith
    have hb_pos : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    apply div_le_div_of_nonneg_right _ hb_pos
    calc
      ((b : ℝ) - (P : ℝ)) / (P : ℝ) * (c : ℝ)
          ≤ ((b / P : ℕ) : ℝ) * (c : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv_ge (Nat.cast_nonneg c)
      _ = ((b / P * c : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((T ∩ Set.Iio b).ncard : ℝ) := by exact_mod_cast hcard_ge
  · filter_upwards [Filter.eventually_ge_atTop 1] with b hb
    have hcard_univ : (Set.univ ∩ Set.Iio b).ncard = b := by
      rw [Set.univ_inter]
      simp
    rw [Set.inter_univ, hcard_univ]
    have hq_ge : b ≤ (b / P + 1) * P := by
      have h1 := Nat.div_add_mod b P
      have h2 := Nat.mod_lt b hP
      nlinarith
    have hsub : T ∩ Set.Iio b ⊆ T ∩ Set.Iio ((b / P + 1) * P) :=
      Set.inter_subset_inter_right T (Set.Iio_subset_Iio hq_ge)
    have hfin : (T ∩ Set.Iio ((b / P + 1) * P)).Finite :=
      (Set.finite_Iio _).subset Set.inter_subset_right
    have hcard_le : (T ∩ Set.Iio b).ncard ≤ (b / P + 1) * c := by
      rw [← ncard_inter_Iio_periodic hper (b / P + 1)]
      exact Set.ncard_le_ncard hsub hfin
    have hdiv_le : ((b / P + 1 : ℕ) : ℝ) ≤ ((b : ℝ) + (P : ℝ)) / (P : ℝ) := by
      have h1 : (b / P : ℕ) * P ≤ b := Nat.div_mul_le_self b P
      have h1_r : ((b / P : ℕ) : ℝ) * (P : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
      rw [le_div_iff₀ hP_pos_r]
      push_cast
      linarith
    have hb_pos : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    apply div_le_div_of_nonneg_right _ hb_pos
    calc
      ((T ∩ Set.Iio b).ncard : ℝ)
          ≤ (((b / P + 1) * c : ℕ) : ℝ) := by exact_mod_cast hcard_le
      _ = ((b / P + 1 : ℕ) : ℝ) * (c : ℝ) := by push_cast; rfl
      _ ≤ ((b : ℝ) + (P : ℝ)) / (P : ℝ) * (c : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg c)

end Helpers

/--
It is trivial that $S(k)\leq k+1$ since, for example, one can take $n\equiv 1\pmod{(k+1)!}$.
-/
theorem erdos_929.variants.trivial_upper (k : ℕ) : S k ≤ k + 1 := by
  unfold S
  apply Nat.sInf_le
  set P := (k + 1).factorial
  have hP_pos : 0 < P := Nat.factorial_pos (k + 1)
  have hper : ∀ n, n + P ∈ {n : ℕ | AllHaveSmallPrimeFactor (k + 1) k n} ↔
      n ∈ {n : ℕ | AllHaveSmallPrimeFactor (k + 1) k n} := by
    intro n
    simp only [Set.mem_ofPred_eq, AllHaveSmallPrimeFactor]
    constructor <;> intro h i hi <;> rcases h i hi with ⟨p, hp, hple, hdvd⟩
    · refine ⟨p, hp, hple, ?_⟩
      have hpP : p ∣ P := Nat.dvd_factorial hp.pos hple
      have hrew : n + P + i = (n + i) + P := by omega
      rw [hrew] at hdvd
      exact (Nat.dvd_add_left hpP).mp hdvd
    · refine ⟨p, hp, hple, ?_⟩
      have hpP : p ∣ P := Nat.dvd_factorial hp.pos hple
      have hrew : n + P + i = (n + i) + P := by omega
      rw [hrew]
      exact dvd_add hdvd hpP
  have hne : ({n : ℕ | AllHaveSmallPrimeFactor (k + 1) k n} ∩ Set.Iio P).Nonempty := by
    cases k with
    | zero =>
      refine ⟨0, ?_, hP_pos⟩
      intro i hi
      simp at hi
    | succ k' =>
      refine ⟨1, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_Icc] at hi
        refine ⟨(1 + i).minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd (1 + i)⟩
        exact le_trans (Nat.minFac_le (by omega)) (by omega)
      · show 1 < (k' + 2).factorial
        have h2 : 2 ≤ (k' + 2).factorial := by
          calc
            2 = (2).factorial := by decide
            _ ≤ (k' + 2).factorial := Nat.factorial_le (by omega)
        omega
  exact hasPosDensity_of_periodic hP_pos hper hne

end Erdos929
