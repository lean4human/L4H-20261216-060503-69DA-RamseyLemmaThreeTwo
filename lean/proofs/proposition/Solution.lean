import Target
import Mathlib.Tactic

open Finset

theorem ramsey_weight_eq {N : ℕ} (p : Fin N → ℝ) (V : Fin N → Prop) [DecidablePred V] :
    ramseyWeightOf p V = ∑ z, if V z then p z else 0 := by
  classical
  rw [ramseyWeightOf, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by congr

theorem ramsey_ball_pair {N : ℕ} {T : Fin N → Fin N → Prop} (hT : ramseyIsTournament T)
    (χ : Fin N → Fin N → ℝ) (s : Fin N → ℝ) (y : Fin N)
    (hχ : ∀ x z, χ x z = by classical exact if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then 1 else 0)
    (hs : ∀ z, s z = by classical exact if T y z then 1 else -1) (x z : Fin N) :
    (1 + s x * s z) / 2 - (if x = z then 1 else 0) ≤ χ x z + χ z x := by
  classical
  rw [hχ, hχ, hs, hs]
  by_cases hxz : x = z
  · subst hxz
    by_cases h1 : T y x <;> by_cases h2 : T x x <;> simp [h1, h2]
  · have h := hT.2 x z hxz
    by_cases h1 : T y x <;> by_cases h2 : T y z <;> by_cases h3 : T x z <;>
      by_cases h4 : T z x <;> simp_all

theorem ramsey_two_one : ramseyLemmaTwoOne := by
  classical
  intro N T hT L hL p hp hcap y ρ hρ
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin N → Fin N → ℝ, ∀ x z, χ x z =
    if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin N → ℝ, ∀ z, s z = if T y z then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have hχ0 : ∀ x z, 0 ≤ χ x z := fun x z => by
    rw [hχ]
    split_ifs <;> norm_num
  obtain ⟨B, hB⟩ : ∃ B, B = ramseyBall T p y ρ := ⟨_, rfl⟩
  rw [← hB]
  have hdist : ∀ x ∈ B, ∑ z ∈ B, p z * χ x z ≤ ρ := by
    intro x hx
    have hx' : ramseyDistance T p x y ≤ ρ := by
      rw [hB] at hx
      simpa [ramseyBall] using hx
    refine le_trans ?_ hx'
    have e : ramseyDistance T p x y = ∑ z, p z * χ x z := by
      simp only [ramseyDistance, ramseyWeightOf, hχ, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ => by congr
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => mul_nonneg (hp0 z) (hχ0 x z)
  obtain ⟨W, hW⟩ : ∃ W, W = B.sum p := ⟨_, rfl⟩
  rw [← hW]
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg fun z _ => hp0 z
  have hS : ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z ≤ ρ * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have h := mul_le_mul_of_nonneg_left (hdist x hx) (hp0 x)
    rw [Finset.mul_sum] at h
    calc ∑ z ∈ B, p x * p z * χ x z = ∑ z ∈ B, p x * (p z * χ x z) :=
          Finset.sum_congr rfl fun z _ => by ring
      _ ≤ p x * ρ := h
      _ = ρ * p x := by ring
  have hswap : ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ z x = ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have hlow : ∑ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) ≤
      ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp0 x) (hp0 z))
    exact ramsey_ball_pair hT χ s y (fun x z => by rw [hχ]) (fun z => by rw [hs]) x z
  have hright : ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) ≤ 2 * (ρ * W) := by
    have e : ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) =
        ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z + ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ z x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e, hswap]
    linarith
  have hleft : ∑ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
      (W ^ 2 + (∑ x ∈ B, p x * s x) ^ 2) / 2 - ∑ x ∈ B, p x ^ 2 := by
    have e1 : ∀ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
        p x * W / 2 + p x * s x * (∑ z ∈ B, p z * s z) / 2 - p x ^ 2 := by
      intro x hx
      have e2 : ∀ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
          p x / 2 * p z + p x * s x / 2 * (p z * s z) - (if x = z then p x * p z else 0) := by
        intro z _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left hx, ← hW]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, ← hW]
    ring
  have hsq : ∑ x ∈ B, p x ^ 2 ≤ 1 / L * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hcap x) (hp0 x)
  have hfin : W ^ 2 / 2 ≤ W * (2 * ρ + 1 / L) := by
    have := sq_nonneg (∑ x ∈ B, p x * s x)
    nlinarith [hlow, hright, hleft, hsq]
  have e3 : 2 / L = 2 * (1 / L) := by ring
  have hL' : 0 < 1 / L := by positivity
  rcases hW0.eq_or_lt with h | h
  · rw [← h, e3]
    positivity
  · rw [e3]
    nlinarith

theorem ramsey_greedy {ι : Type*} [DecidableEq ι] (s : ι → ℕ) (R : ι → ι → Prop)
    (hsymm : ∀ a b, R a b → R b a) (hrefl : ∀ a, R a a) (X : Finset ι) :
    ∃ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ R a b) ∧
      ∀ k ∈ X, ∃ l ∈ K, s k ≤ s l ∧ R k l := by
  refine Finset.induction_on_min_value s X ⟨∅, Finset.Subset.refl _, by simp, by simp⟩ ?_
  · intro a X _ hmin ih
    obtain ⟨K, hKX, hK, hcov⟩ := ih
    by_cases h : ∃ l ∈ K, R a l
    · obtain ⟨l, hl, hal⟩ := h
      refine ⟨K, hKX.trans (Finset.subset_insert _ _), hK, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact ⟨l, hl, hmin l (hKX hl), hal⟩
      · exact hcov k hk
    · refine ⟨insert a K, Finset.insert_subset_insert a hKX, ?_, fun k hk => ?_⟩
      · intro b hb c hc hbc hR
        rcases Finset.mem_insert.1 hb with rfl | hb' <;> rcases Finset.mem_insert.1 hc with rfl | hc'
        · exact hbc rfl
        · exact h ⟨c, hc', hR⟩
        · exact h ⟨b, hb', hsymm _ _ hR⟩
        · exact hK b hb' c hc' hbc hR
      · rcases Finset.mem_insert.1 hk with rfl | hk
        · exact ⟨k, Finset.mem_insert_self _ _, le_rfl, hrefl k⟩
        · obtain ⟨l, hl, h1⟩ := hcov k hk
          exact ⟨l, Finset.mem_insert_of_mem hl, h1⟩

theorem ramsey_weight_mono {N : ℕ} {p : Fin N → ℝ} (hp : ∀ z, 0 ≤ p z) {V W : Fin N → Prop}
    (h : ∀ z, V z → W z) : ramseyWeightOf p V ≤ ramseyWeightOf p W := by
  classical
  rw [ramseyWeightOf, ramseyWeightOf]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hp z
  rw [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, h z hz.2⟩

theorem ramsey_weight_nonneg {N : ℕ} {p : Fin N → ℝ} (hp : ∀ z, 0 ≤ p z) (V : Fin N → Prop) :
    0 ≤ ramseyWeightOf p V := by
  classical
  rw [ramseyWeightOf]
  exact Finset.sum_nonneg fun z _ => hp z

theorem ramsey_dist_self {N : ℕ} (T : Fin N → Fin N → Prop) (p : Fin N → ℝ) (x : Fin N) :
    ramseyDistance T p x x = 0 := by
  classical
  rw [ramseyDistance, ramsey_weight_eq]
  simp

theorem ramsey_dist_comm {N : ℕ} (T : Fin N → Fin N → Prop) (p : Fin N → ℝ) (x y : Fin N) :
    ramseyDistance T p x y = ramseyDistance T p y x := by
  rw [ramseyDistance, ramseyDistance]
  congr 1
  funext z
  exact propext or_comm

theorem ramsey_dist_triangle {N : ℕ} (T : Fin N → Fin N → Prop) {p : Fin N → ℝ}
    (hp : ∀ z, 0 ≤ p z) (x y w : Fin N) :
    ramseyDistance T p x y ≤ ramseyDistance T p x w + ramseyDistance T p w y := by
  classical
  rw [ramseyDistance, ramseyDistance, ramseyDistance, ramsey_weight_eq, ramsey_weight_eq,
    ramsey_weight_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have := hp z
  by_cases h1 : T x z <;> by_cases h2 : T y z <;> by_cases h3 : T w z <;> simp [h1, h2, h3, this]

theorem ramsey_mem_ball {N : ℕ} {T : Fin N → Fin N → Prop} {p : Fin N → ℝ} {y x : Fin N}
    {r : ℝ} : x ∈ ramseyBall T p y r ↔ ramseyDistance T p x y ≤ r := by
  classical
  rw [ramseyBall]
  simp

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro N T hT h hh p hp hcap
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 12 * (h : ℝ) := ⟨_, rfl⟩
  rw [← hL] at hcap ⊢
  have hL0 : 0 < L := by rw [hL]; positivity
  suffices H : ∀ k ≤ h, ∃ S : Finset (Fin N), S.card = k ∧ (∀ z ∈ S, 0 < p z) ∧
      ramseyScattered T p L S from H h le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅, rfl, by simp, fun y t => by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, hSk, hSp, hS⟩ := ih (by omega)
    obtain ⟨B, hB⟩ : ∃ B : Fin N × ℕ → Finset (Fin N),
        ∀ a, B a = ramseyBall T p a.1 ((a.2 : ℝ) / L) := ⟨_, fun _ => rfl⟩
    obtain ⟨X, hX⟩ : ∃ X : Finset (Fin N × ℕ), ∀ a, a ∈ X ↔ (S ∩ B a).card = a.2 + 1 := by
      refine ⟨(Finset.univ ×ˢ Finset.range k).filter fun a => (S ∩ B a).card = a.2 + 1,
        fun a => ?_⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, ?_⟩, h⟩⟩
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := B a))
      omega
    have hself : ∀ a : Fin N × ℕ, a.1 ∈ B a := fun a => by
      rw [hB, ramsey_mem_ball, ramsey_dist_self]
      positivity
    obtain ⟨K, hKX, hK, hcov⟩ := ramsey_greedy (fun a : Fin N × ℕ => a.2)
      (fun a b => ∃ w, w ∈ B a ∧ w ∈ B b) (fun a b ⟨w, h1, h2⟩ => ⟨w, h2, h1⟩)
      (fun a => ⟨a.1, hself a, hself a⟩) X
    have hcount : ∑ a ∈ K, (a.2 + 1) ≤ k := by
      rw [← hSk]
      calc ∑ a ∈ K, (a.2 + 1) = ∑ a ∈ K, (S ∩ B a).card :=
            Finset.sum_congr rfl fun a ha => ((hX a).1 (hKX ha)).symm
        _ = (K.biUnion fun a => S ∩ B a).card := by
            rw [Finset.card_biUnion]
            intro a ha b hb hab
            refine Finset.disjoint_left.2 fun w hw1 hw2 => ?_
            exact hK a ha b hb hab ⟨w, (Finset.mem_inter.1 hw1).2, (Finset.mem_inter.1 hw2).2⟩
        _ ≤ S.card := Finset.card_le_card fun w hw => by
            obtain ⟨a, _, hw⟩ := Finset.mem_biUnion.1 hw
            exact (Finset.mem_inter.1 hw).1
    obtain ⟨z, hz, hzX⟩ : ∃ z, 0 < p z ∧ ∀ a ∈ X, z ∉ B a := by
      by_contra hcon
      push Not at hcon
      have hball : ∀ a : Fin N × ℕ, ∑ z, (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L))
          then p z else 0) ≤ 12 / L * ((a.2 + 1 : ℕ) : ℝ) := by
        intro a
        have h1 := ramsey_two_one N T hT L hL0 p hp hcap a.1 (3 * ((a.2 : ℝ) / L)) (by positivity)
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        refine h1.trans ?_
        have e : 12 / L * ((a.2 + 1 : ℕ) : ℝ) =
            4 * (3 * ((a.2 : ℝ) / L)) + 2 / L + 10 * (1 / L) := by
          push_cast
          ring
        rw [e]
        have : 0 < 1 / L := by positivity
        linarith
      have h1 : (1 : ℝ) ≤ 12 / L * k := by
        calc (1 : ℝ) = ∑ z, p z := hp.2.symm
          _ ≤ ∑ z, ∑ a ∈ K, (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) then p z else 0) := by
              refine Finset.sum_le_sum fun z _ => ?_
              have hnn : ∀ a ∈ K, 0 ≤ (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L))
                  then p z else 0) := fun a _ => by
                split_ifs
                · exact hp0 z
                · exact le_rfl
              rcases (hp0 z).eq_or_lt with h0 | h0
              · rw [← h0] at hnn ⊢
                exact Finset.sum_nonneg hnn
              · obtain ⟨b, hb, hzb⟩ := hcon z h0
                obtain ⟨a, ha, hba, w, hwb, hwa⟩ := hcov b hb
                have hza : z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) := by
                  rw [hB, ramsey_mem_ball] at hzb hwb hwa
                  rw [ramsey_mem_ball]
                  have t1 := ramsey_dist_triangle T hp0 z a.1 w
                  have t2 := ramsey_dist_triangle T hp0 z w b.1
                  rw [ramsey_dist_comm T p b.1 w] at t2
                  have hba' : (b.2 : ℝ) / L ≤ (a.2 : ℝ) / L :=
                    div_le_div_of_nonneg_right (by exact_mod_cast hba) hL0.le
                  linarith
                calc p z = (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) then p z else 0) :=
                      (ite_eq_left hza).symm
                  _ ≤ _ := Finset.single_le_sum hnn ha
          _ = ∑ a ∈ K, ∑ z, (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) then p z else 0) :=
              Finset.sum_comm
          _ ≤ ∑ a ∈ K, 12 / L * ((a.2 + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun a _ => hball a
          _ = 12 / L * ((∑ a ∈ K, (a.2 + 1) : ℕ) : ℝ) := by
              rw [← Finset.mul_sum, Nat.cast_sum]
          _ ≤ 12 / L * k := by
              refine mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ hL0, hL] at h1
      have h2 : (k : ℝ) + 1 ≤ h := by exact_mod_cast hk
      linarith
    have hzS : z ∉ S := by
      intro hzS
      refine hzX (z, 0) ((hX _).2 ?_) (hself (z, 0))
      refine le_antisymm ?_ ?_
      · have := hS z 0
        rw [hB]
        exact this
      · exact Finset.card_pos.2 ⟨z, Finset.mem_inter.2 ⟨hzS, hself (z, 0)⟩⟩
    refine ⟨insert z S, by rw [Finset.card_insert_of_notMem hzS, hSk], fun w hw => ?_,
      fun y t => ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hz
      · exact hSp w hw
    · have h1 := hS y t
      by_cases hzb : z ∈ ramseyBall T p y ((t : ℝ) / L)
      · have h2 : (S ∩ ramseyBall T p y ((t : ℝ) / L)).card ≠ t + 1 := fun h2 =>
          hzX (y, t) ((hX _).2 (by rw [hB]; exact h2)) (by rw [hB]; exact hzb)
        rw [Finset.insert_inter_of_mem hzb]
        have := Finset.card_insert_le z (S ∩ ramseyBall T p y ((t : ℝ) / L))
        omega
      · rw [Finset.insert_inter_of_notMem hzb]
        exact h1
