/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.Completeness
public import Papers.arxiv_2503_03509.Optimality
public import Papers.arxiv_2503_03509.Roadmap
public import Papers.arxiv_2503_03509.RoadmapTheorems
public import Papers.arxiv_2503_03509.Heuristic
public import Papers.arxiv_2503_03509.Shortcutting

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses for Headline MRMG Theorems

This module provides unconditional, non-degenerate joint-hypothesis witnesses on a 2-robot
composite configuration space `CompositeRobotSpace (fun _ : Fin 2 => ℝ)` with two modes (`0`
non-terminal, `1` terminal), bounded collision-free workspace `(-2, 2)²`, a zero-measure
transition hyperplane `{q | q 0 = 1}`, uniform probability measure `μQ` on `[-2, 2]²`, transition
measure `ν` supported on the transition hyperplane, and the Eq. (2) regularized makespan cost
`paperCostSeminorm` with `w = 1 / 10`.
-/

open scoped BigOperators ENNReal
open MeasureTheory Filter

namespace Papers.arxiv_2503_03509

private abbrev WitnessQ := CompositeRobotSpace (fun _ : Fin 2 => ℝ)

private def witnessPt (t : ℝ) : WitnessQ := fun i => if i = 0 then t else 0

private noncomputable def witnessUnitMeasure : Measure ℝ :=
  (4 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) 2)

private instance : IsProbabilityMeasure witnessUnitMeasure := by
  refine ⟨?_⟩
  unfold witnessUnitMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have h4 : (2 : ℝ) - (-2 : ℝ) = 4 := by norm_num
  rw [h4, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def witnessMuQ : Measure WitnessQ :=
  Measure.pi (fun _ : Fin 2 => witnessUnitMeasure)

private instance : IsProbabilityMeasure witnessMuQ := by
  unfold witnessMuQ
  infer_instance

private noncomputable def witnessNu : Fin 2 → Measure WitnessQ :=
  fun _ => Measure.dirac (witnessPt 1)

private instance (m : Fin 2) : IsProbabilityMeasure (witnessNu m) := by
  unfold witnessNu
  infer_instance

open Classical in
private noncomputable def witnessProblem : MRMGProblem WitnessQ (Fin 2) where
  free m := if m = 0 then { q | ∀ i : Fin 2, -2 < q i ∧ q i < 2 } else Set.univ
  qStart := witnessPt 0
  mStart := 0
  hStartFree := by
    simp only [↓reduceIte, Set.mem_ofPred_eq, witnessPt]
    intro i
    split_ifs <;> norm_num
  terminalModes := {1}
  nextModes m q := if m = 0 ∧ q 0 = 1 then {1} else ∅
  maxBranching := 1
  hBranching m q := by
    split_ifs <;> simp

private noncomputable def witnessParams : RRTParams where
  η := 1
  hη := zero_lt_one
  p := 1 / 2
  hp_pos := by norm_num
  hp_lt_one := by norm_num
  ε := 1 / 4
  hε_nonneg := by norm_num
  hε_lt_one := by norm_num
  pTrans := 1 / 4
  hpTrans_pos := by norm_num
  hpTrans_lt_one := by norm_num

private noncomputable def witnessCost : CostSeminorm WitnessQ :=
  paperCostSeminorm (fun _ : Fin 2 => ℝ) (1 / 10) (by norm_num) (by norm_num)

private lemma witnessMuQ_ball_pos {q : WitnessQ}
    (hq : ∀ i : Fin 2, -1 ≤ q i ∧ q i ≤ 1) {r : ℝ} (hr : 0 < r) :
    0 < witnessMuQ (Metric.ball q r) := by
  let s : ℝ := min (r / 2) (1 / 2)
  have hs : 0 < s := lt_min (half_pos hr) (by norm_num)
  have hsub : Set.univ.pi (fun i : Fin 2 => Set.Ioo (q i - s) (q i + s)) ⊆ Metric.ball q r := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
    intro i
    have hi := hx i (Set.mem_univ i)
    rw [Set.mem_Ioo] at hi
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    have hs_lt : s < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    constructor <;> linarith
  have h1d : ∀ i : Fin 2, 0 < witnessUnitMeasure (Set.Ioo (q i - s) (q i + s)) := by
    intro i
    unfold witnessUnitMeasure
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo]
    have hIoo_sub : Set.Ioo (q i - s) (q i + s) ⊆ Set.Icc (-2 : ℝ) 2 := by
      intro y hy
      have hqi := hq i
      have hs_le : s ≤ 1 / 2 := min_le_right _ _
      constructor <;> linarith [hy.1, hy.2]
    rw [Set.inter_eq_left.mpr hIoo_sub, Real.volume_Ioo]
    exact ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hpos_box : 0 < witnessMuQ (Set.univ.pi (fun i : Fin 2 => Set.Ioo (q i - s) (q i + s))) := by
    unfold witnessMuQ
    rw [Measure.pi_pi, Fin.prod_univ_two]
    exact ENNReal.mul_pos (h1d 0).ne' (h1d 1).ne'
  exact lt_of_lt_of_le hpos_box (measure_mono hsub)

private noncomputable def witnessRobustPlan : RobustPlan witnessProblem where
  K := 1
  δ := 1 / 2
  hδ := by norm_num
  U := fun k => if k.val = 0 then {0} else {1}
  hStartMode := by simp [witnessProblem]
  hTerminal := by
    intro m hm
    have hne : (Fin.last 1).val ≠ 0 := by decide
    simp only [hne, ↓reduceIte, Set.mem_singleton_iff] at hm
    subst hm
    exact Set.mem_singleton _
  σ := fun _ t => witnessPt t
  hCont := by
    intro _
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = 0
    · simp only [witnessPt, hi, ↓reduceIte]
      exact continuousOn_id
    · simp only [witnessPt, hi, ↓reduceIte]
      exact continuousOn_const
  hStartPos := by
    intro _
    rfl
  hChainPos := by
    intro k hk
    omega
  hClear := by
    intro k m hm t ht q hq
    have hk0 : k.val = 0 := by omega
    simp only [Fin.val_castSucc, hk0, ↓reduceIte, Set.mem_singleton_iff] at hm
    subst hm
    simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq]
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num)] at hq
    intro i
    have hi := hq i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at hi
    by_cases hi0 : i = 0
    · simp only [witnessPt, hi0, ↓reduceIte] at hi
      constructor <;> linarith [ht.1, ht.2, hi.1, hi.2]
    · simp only [witnessPt, hi0, ↓reduceIte] at hi
      constructor <;> linarith [hi.1, hi.2]

private lemma witnessSamplingAssumptions :
    SamplingAssumptions witnessProblem witnessRobustPlan witnessMuQ witnessNu where
  hFreeBallPos := by
    intro k t ht r hr
    apply witnessMuQ_ball_pos _ hr
    intro i
    by_cases hi : i = 0
    · simp only [witnessRobustPlan, witnessPt, hi, ↓reduceIte]
      exact ⟨by linarith [ht.1], ht.2⟩
    · simp only [witnessRobustPlan, witnessPt, hi, ↓reduceIte]
      norm_num
  hTransPos := by
    intro r hr
    refine ⟨1, zero_lt_one, ?_⟩
    intro k m hm
    have hk0 : k.val = 0 := by
      have hlt := k.isLt
      dsimp only [witnessRobustPlan] at hlt
      omega
    have hm' : m ∈ (if k.val = 0 then ({0} : Set (Fin 2)) else {1}) := hm
    simp only [hk0, ↓reduceIte, Set.mem_singleton_iff] at hm'
    subst hm'
    refine ⟨{witnessPt 1}, measurableSet_singleton _, ?_, ?_, ?_⟩
    · intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      exact Metric.mem_ball_self hr
    · intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      refine ⟨1, ?_, ?_⟩
      · simp [witnessProblem, witnessPt]
      · change (1 : Fin 2) ∈ (if k.val + 1 = 0 then ({0} : Set (Fin 2)) else {1})
        simp
    · simp [witnessNu]

private noncomputable def witnessPolygonalPlan : RobustPolygonalPlan witnessProblem where
  K := 1
  δ := 1 / 2
  hδ := by norm_num
  U := fun k => if k.val = 0 then {0} else {1}
  hStartMode := by simp [witnessProblem]
  hTerminal := by
    intro m hm
    have hne : (Fin.last 1).val ≠ 0 := by decide
    simp only [hne, ↓reduceIte, Set.mem_singleton_iff] at hm
    subst hm
    exact Set.mem_singleton _
  nSeg := fun _ => 1
  hnSeg := fun _ => zero_lt_one
  wp := fun _ j => if j.val = 0 then witnessPt 0 else witnessPt 1
  hStartPos := by
    intro _
    simp [witnessProblem]
  hChainPos := by
    intro k hk
    omega
  hClear := by
    intro k m hm i t ht q hq
    have hk0 : k.val = 0 := by omega
    have hi0 : i.val = 0 := by omega
    simp only [Fin.val_castSucc, hk0, ↓reduceIte, Set.mem_singleton_iff] at hm
    subst hm
    have hpt : (1 - t) • witnessPt 0 + t • witnessPt 1 = witnessPt t := by
      ext r
      by_cases hr : r = 0 <;> simp [witnessPt, hr]
    simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceIte, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, hpt] at hq
    simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq]
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num)] at hq
    intro r
    have hr := hq r
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at hr
    by_cases hr0 : r = 0
    · simp only [witnessPt, hr0, ↓reduceIte] at hr
      constructor <;> linarith [ht.1, ht.2, hr.1, hr.2]
    · simp only [witnessPt, hr0, ↓reduceIte] at hr
      constructor <;> linarith [hr.1, hr.2]

private lemma witnessPolygonalSampling :
    PolygonalSamplingAssumptions witnessProblem witnessPolygonalPlan witnessMuQ witnessNu where
  hFreeBallPos := by
    intro k i t ht r hr
    have hi0 : i.val = 0 := by
      have hlt := i.isLt
      dsimp only [witnessPolygonalPlan] at hlt
      omega
    have hpt : (1 - t) • witnessPolygonalPlan.wp k i.castSucc +
        t • witnessPolygonalPlan.wp k i.succ = witnessPt t := by
      have h0 : witnessPolygonalPlan.wp k i.castSucc = witnessPt 0 := by
        change (if i.val = 0 then witnessPt 0 else witnessPt 1) = witnessPt 0
        simp [hi0]
      have h1 : witnessPolygonalPlan.wp k i.succ = witnessPt 1 := by
        change (if i.val + 1 = 0 then witnessPt 0 else witnessPt 1) = witnessPt 1
        simp
      rw [h0, h1]
      ext j
      by_cases hj : j = 0 <;> simp [witnessPt, hj]
    rw [hpt]
    apply witnessMuQ_ball_pos _ hr
    intro j
    by_cases hj : j = 0
    · simp only [witnessPt, hj, ↓reduceIte]
      exact ⟨by linarith [ht.1], ht.2⟩
    · simp only [witnessPt, hj, ↓reduceIte]
      norm_num
  hTransPos := by
    intro r hr
    refine ⟨1, zero_lt_one, ?_⟩
    intro k m hm
    have hk0 : k.val = 0 := by
      have hlt := k.isLt
      dsimp only [witnessPolygonalPlan] at hlt
      omega
    have hm' : m ∈ (if k.val = 0 then ({0} : Set (Fin 2)) else {1}) := hm
    simp only [hk0, ↓reduceIte, Set.mem_singleton_iff] at hm'
    subst hm'
    refine ⟨{witnessPt 1}, measurableSet_singleton _, ?_, ?_, ?_⟩
    · intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      dsimp only [witnessPolygonalPlan]
      simp only [Fin.val_last, one_ne_zero, ↓reduceIte]
      exact Metric.mem_ball_self hr
    · intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      refine ⟨1, ?_, ?_⟩
      · simp [witnessProblem, witnessPt]
      · change (1 : Fin 2) ∈ (if k.val + 1 = 0 then ({0} : Set (Fin 2)) else {1})
        simp
    · simp [witnessNu]

private noncomputable def witnessParamsMarkov : RRTParams where
  η := 4
  hη := by norm_num
  p := 1 / 2
  hp_pos := by norm_num
  hp_lt_one := by norm_num
  ε := 1 / 4
  hε_nonneg := by norm_num
  hε_lt_one := by norm_num
  pTrans := 1 / 4
  hpTrans_pos := by norm_num
  hpTrans_lt_one := by norm_num

private abbrev WitnessStep := Bool × Bool × WitnessQ

private abbrev WitnessOmega := ℕ → WitnessStep

private noncomputable def witnessFairCoin : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true

private instance : IsProbabilityMeasure witnessFairCoin := by
  refine ⟨?_⟩
  unfold witnessFairCoin
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private noncomputable def witnessTransCoin : Measure Bool :=
  ENNReal.ofReal (3 / 4) • Measure.dirac false + ENNReal.ofReal (1 / 4) • Measure.dirac true

private instance : IsProbabilityMeasure witnessTransCoin := by
  refine ⟨?_⟩
  unfold witnessTransCoin
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private noncomputable def witnessStepMeasure : Measure WitnessStep :=
  witnessFairCoin.prod (witnessTransCoin.prod witnessMuQ)

private instance : IsProbabilityMeasure witnessStepMeasure := by
  unfold witnessStepMeasure
  infer_instance

private noncomputable def witnessMarkovMeasure : Measure WitnessOmega :=
  Measure.infinitePi (fun _ : ℕ => witnessStepMeasure)

private instance : IsProbabilityMeasure witnessMarkovMeasure := by
  unfold witnessMarkovMeasure
  infer_instance

open Classical in
private noncomputable def witnessMarkovState : ℕ → WitnessOmega → RRTState WitnessQ (Fin 2)
  | 0, _ => initState witnessProblem
  | t + 1, ω =>
    let s := witnessMarkovState t ω
    let m : Fin 2 := if (1 : Fin 2) ∈ s.reached ∧ (ω t).1 then 1 else 0
    let q : WitnessQ := if (ω t).2.1 then witnessPt 1 else (ω t).2.2
    rrtStep witnessProblem witnessParamsMarkov.η s m q

private lemma witnessMarkovState_valid (t : ℕ) (ω : WitnessOmega) :
    ValidState witnessProblem (witnessMarkovState t ω) := by
  induction t with
  | zero => exact validState_init witnessProblem
  | succ t ih => exact validState_rrtStep _ _ _ ih

private lemma witness_validPath_zero_free {q : WitnessQ}
    (hp : ValidPath witnessProblem q 0) : q ∈ witnessProblem.free 0 := by
  cases hp with
  | start => exact witnessProblem.hStartFree
  | move _ hseg =>
    have h1 := hseg 1 zero_le_one le_rfl
    simpa using h1
  | transition _ hnext =>
    simp only [witnessProblem] at hnext
    split_ifs at hnext <;> simp at hnext

private lemma witness_free0_norm_le_four {v q : WitnessQ}
    (hv : v ∈ witnessProblem.free 0) (hq : q ∈ witnessProblem.free 0) :
    ‖q - v‖ ≤ 4 := by
  simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq] at hv hq
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(hv i).1, (hv i).2, (hq i).1, (hq i).2]

private lemma witness_free0_segmentFree {v q : WitnessQ}
    (hv : v ∈ witnessProblem.free 0) (hq : q ∈ witnessProblem.free 0) :
    SegmentFree (witnessProblem.free 0) v q := by
  simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq] at hv hq ⊢
  intro t ht0 ht1 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hmin : -2 < min (v i) (q i) := lt_min (hv i).1 (hq i).1
  have hmax : max (v i) (q i) < 2 := max_lt (hv i).2 (hq i).2
  constructor
  · nlinarith [min_le_left (v i) (q i), min_le_right (v i) (q i)]
  · nlinarith [le_max_left (v i) (q i), le_max_right (v i) (q i)]

private lemma witness_unsolved_reached_eq {s : RRTState WitnessQ (Fin 2)}
    (hs : ValidState witnessProblem s) (hnsol : ¬ solved witnessProblem s) :
    s.reached = {0} := by
  have h1 : (1 : Fin 2) ∉ s.reached := fun hmem => hnsol ⟨1, hmem, Set.mem_singleton 1⟩
  ext m
  simp only [Finset.mem_singleton]
  constructor
  · intro hm
    fin_cases m
    · rfl
    · exact absurd hm h1
  · rintro rfl
    rcases hs.hReachedNonempty with ⟨m', hm'⟩
    fin_cases m'
    · exact hm'
    · exact absurd hm' h1

private lemma witness_pt1_mem_free0 : witnessPt 1 ∈ witnessProblem.free 0 := by
  simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq, witnessPt]
  intro i
  split_ifs <;> norm_num

private def witnessGoodQ : Set WitnessQ :=
  Set.univ.pi (fun i : Fin 2 => if i = 0 then Set.Ioo (-2 : ℝ) 2 \ {1} else Set.Ioo (-2 : ℝ) 2)

private lemma witnessGoodQ_measurable : MeasurableSet witnessGoodQ := by
  apply MeasurableSet.univ_pi
  intro i
  split_ifs
  · exact measurableSet_Ioo.diff (measurableSet_singleton 1)
  · exact measurableSet_Ioo

private lemma witnessGoodQ_mem_free0 {q : WitnessQ} (hq : q ∈ witnessGoodQ) :
    q ∈ witnessProblem.free 0 := by
  simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq]
  intro i
  have hi := hq i (Set.mem_univ i)
  by_cases h0 : i = 0
  · simp only [h0, ↓reduceIte] at hi
    exact hi.1
  · simp only [h0, ↓reduceIte] at hi
    exact hi

private lemma witnessGoodQ_zero_ne_one {q : WitnessQ} (hq : q ∈ witnessGoodQ) : q 0 ≠ 1 := by
  have h0 := hq 0 (Set.mem_univ 0)
  simp only [↓reduceIte, Set.mem_sdiff, Set.mem_singleton_iff] at h0
  exact h0.2

private lemma witnessUnitMeasure_Ioo : witnessUnitMeasure (Set.Ioo (-2 : ℝ) 2) = 1 := by
  unfold witnessUnitMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self, Real.volume_Ioo]
  have h4 : (2 : ℝ) - (-2 : ℝ) = 4 := by norm_num
  rw [h4, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma witnessUnitMeasure_Ioo_diff_one :
    witnessUnitMeasure (Set.Ioo (-2 : ℝ) 2 \ {1}) = 1 := by
  have h1 : witnessUnitMeasure {1} = 0 := by
    unfold witnessUnitMeasure
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton 1)]
    have hsub : ({1} : Set ℝ) ∩ Set.Icc (-2 : ℝ) 2 ⊆ {1} := Set.inter_subset_left
    have h0 : (volume : Measure ℝ) ({1} ∩ Set.Icc (-2 : ℝ) 2) = 0 :=
      measure_mono_null hsub (Real.volume_singleton)
    rw [h0, mul_zero]
  rw [measure_sdiff_null h1, witnessUnitMeasure_Ioo]

private lemma witnessMuQ_goodQ : witnessMuQ witnessGoodQ = 1 := by
  unfold witnessMuQ witnessGoodQ
  rw [Measure.pi_pi, Fin.prod_univ_two]
  simp [witnessUnitMeasure_Ioo_diff_one, witnessUnitMeasure_Ioo]

private lemma witness_rrtStep_pt1_solved {s : RRTState WitnessQ (Fin 2)}
    (hs : ValidState witnessProblem s) (hnsol : ¬ solved witnessProblem s) :
    solved witnessProblem (rrtStep witnessProblem witnessParamsMarkov.η s 0 (witnessPt 1)) := by
  have hreach : s.reached = {0} := witness_unsolved_reached_eq hs hnsol
  have h0mem : (0 : Fin 2) ∈ s.reached := by simp [hreach]
  have hV : (modeNodes s 0).Nonempty := hs.hModeNodesNonempty 0 h0mem
  set vNear := nearestNeighbor (modeNodes s 0) hV (witnessPt 1)
  have hvMem : (vNear, (0 : Fin 2)) ∈ s.nodes :=
    mem_modeNodes_iff.mp (nearestNeighbor_mem (modeNodes s 0) hV (witnessPt 1))
  have hvFree : vNear ∈ witnessProblem.free 0 :=
    witness_validPath_zero_free (hs.hNodesValid (vNear, 0) hvMem)
  have hdist : ‖witnessPt 1 - vNear‖ ≤ witnessParamsMarkov.η :=
    witness_free0_norm_le_four hvFree witness_pt1_mem_free0
  have hsteer : steer witnessParamsMarkov.η vNear (witnessPt 1) = witnessPt 1 := by
    unfold steer
    simp [hdist]
  have hseg : SegmentFree (witnessProblem.free 0) vNear
      (steer witnessParamsMarkov.η vNear (witnessPt 1)) := by
    rw [hsteer]
    exact witness_free0_segmentFree hvFree witness_pt1_mem_free0
  refine ⟨1, ?_, Set.mem_singleton 1⟩
  dsimp only [vNear] at hsteer hseg
  unfold rrtStep
  simp only [hV, ↓reduceDIte]
  rw [dite_eq_left_of_eq_true (eq_true hseg)]
  simp only [hsteer]
  apply Finset.mem_union_right
  simp [witnessProblem, witnessPt]

private lemma witness_rrtStep_goodQ_unsolved {s : RRTState WitnessQ (Fin 2)}
    (hs : ValidState witnessProblem s) (hnsol : ¬ solved witnessProblem s)
    {q : WitnessQ} (hq : q ∈ witnessGoodQ) :
    ¬ solved witnessProblem (rrtStep witnessProblem witnessParamsMarkov.η s 0 q) := by
  have hreach : s.reached = {0} := witness_unsolved_reached_eq hs hnsol
  have h0mem : (0 : Fin 2) ∈ s.reached := by simp [hreach]
  have hV : (modeNodes s 0).Nonempty := hs.hModeNodesNonempty 0 h0mem
  set vNear := nearestNeighbor (modeNodes s 0) hV q
  have hvMem : (vNear, (0 : Fin 2)) ∈ s.nodes :=
    mem_modeNodes_iff.mp (nearestNeighbor_mem (modeNodes s 0) hV q)
  have hvFree : vNear ∈ witnessProblem.free 0 :=
    witness_validPath_zero_free (hs.hNodesValid (vNear, 0) hvMem)
  have hqFree : q ∈ witnessProblem.free 0 := witnessGoodQ_mem_free0 hq
  have hdist : ‖q - vNear‖ ≤ witnessParamsMarkov.η :=
    witness_free0_norm_le_four hvFree hqFree
  have hsteer : steer witnessParamsMarkov.η vNear q = q := by
    unfold steer
    simp [hdist]
  have hseg : SegmentFree (witnessProblem.free 0) vNear
      (steer witnessParamsMarkov.η vNear q) := by
    rw [hsteer]
    exact witness_free0_segmentFree hvFree hqFree
  have hnext : witnessProblem.nextModes 0 q = ∅ := by
    simp [witnessProblem, witnessGoodQ_zero_ne_one hq]
  have hreach' : (rrtStep witnessProblem witnessParamsMarkov.η s 0 q).reached = {0} := by
    dsimp only [vNear] at hsteer hseg
    unfold rrtStep
    simp only [hV, ↓reduceDIte]
    rw [dite_eq_left_of_eq_true (eq_true hseg)]
    simp only [hsteer, hnext, Finset.union_empty, hreach]
  rintro ⟨m, hm, hterm⟩
  rw [hreach', Finset.mem_singleton] at hm
  subst hm
  simp [witnessProblem] at hterm

open Classical in
private lemma witness_stepOp_iter_eq (k : ℕ) {s : RRTState WitnessQ (Fin 2)}
    (hs : ValidState witnessProblem s) :
    (stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu)^[k]
        (solvedIndicator witnessProblem) s =
      if solved witnessProblem s then 1 else ENNReal.ofReal (1 - (3 / 4 : ℝ) ^ k) := by
  induction k generalizing s with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, sub_self, ENNReal.ofReal_zero]
    unfold solvedIndicator stateInd
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hsol : solved witnessProblem s
    · simp only [hsol, ↓reduceIte]
      have hstep : ∀ m q,
          (stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu)^[k]
              (solvedIndicator witnessProblem)
              (rrtStep witnessProblem witnessParamsMarkov.η s m q) = 1 := by
        intro m q
        rw [ih (validState_rrtStep _ _ _ hs)]
        have hsol' : solved witnessProblem (rrtStep witnessProblem witnessParamsMarkov.η s m q) :=
          solved_mono_rrtStep witnessProblem witnessParamsMarkov.η m q hsol
        simp only [hsol', ↓reduceIte]
      have heq_one :
          stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu
              ((stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu)^[k]
                (solvedIndicator witnessProblem)) s =
            stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu (fun _ => 1) s := by
        conv_lhs => rw [stepOp]
        conv_rhs => rw [stepOp]
        apply Finset.sum_congr rfl
        intro m _
        congr 1
        simp_rw [hstep m]
      rw [heq_one, stepOp_const witnessProblem witnessParamsMarkov witnessMuQ witnessNu 1 hs]
    · simp only [hsol, ↓reduceIte]
      have hreach : s.reached = {0} := witness_unsolved_reached_eq hs hsol
      have hw0 : modeWeight witnessParamsMarkov s 0 = 1 := by
        have hsum := sum_modeWeight witnessParamsMarkov hs
        simpa [hreach] using hsum
      conv_lhs => rw [stepOp]
      rw [hreach, Finset.sum_singleton, hw0, one_mul]
      have hae : ∀ᵐ q ∂witnessMuQ, q ∈ witnessGoodQ := by
        rw [ae_iff]
        have hcompl : witnessMuQ witnessGoodQᶜ = 0 := by
          rw [prob_compl_eq_zero_iff witnessGoodQ_measurable]
          exact witnessMuQ_goodQ
        simpa [Set.compl_def] using hcompl
      have hint_free :
          ∫⁻ q, (stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu)^[k]
              (solvedIndicator witnessProblem)
              (rrtStep witnessProblem witnessParamsMarkov.η s 0 q) ∂witnessMuQ =
            ENNReal.ofReal (1 - (3 / 4 : ℝ) ^ k) := by
        have hcongr :
            (fun q => (stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu)^[k]
              (solvedIndicator witnessProblem)
              (rrtStep witnessProblem witnessParamsMarkov.η s 0 q)) =ᵐ[witnessMuQ]
              fun _ => ENNReal.ofReal (1 - (3 / 4 : ℝ) ^ k) := by
          filter_upwards [hae] with q hq
          rw [ih (validState_rrtStep _ _ _ hs)]
          simp only [witness_rrtStep_goodQ_unsolved hs hsol hq, ↓reduceIte]
        rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
      have hint_trans :
          ∫⁻ q, (stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu)^[k]
              (solvedIndicator witnessProblem)
              (rrtStep witnessProblem witnessParamsMarkov.η s 0 q) ∂(witnessNu 0) = 1 := by
        change ∫⁻ q, (stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu)^[k]
            (solvedIndicator witnessProblem)
            (rrtStep witnessProblem witnessParamsMarkov.η s 0 q) ∂(Measure.dirac (witnessPt 1)) = 1
        rw [lintegral_dirac]
        rw [ih (validState_rrtStep _ _ _ hs)]
        simp only [witness_rrtStep_pt1_solved hs hsol, ↓reduceIte]
      rw [hint_free, hint_trans, mul_one]
      have hp1 : 1 - witnessParamsMarkov.pTrans = (3 / 4 : ℝ) := by
        dsimp [witnessParamsMarkov]; norm_num
      have hp2 : witnessParamsMarkov.pTrans = (1 / 4 : ℝ) := rfl
      rw [hp1, hp2]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      have hnonneg : 0 ≤ (3 / 4 : ℝ) * (1 - (3 / 4 : ℝ) ^ k) := by
        have hpow : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      rw [← ENNReal.ofReal_add hnonneg (by norm_num)]
      congr 1
      ring

private def witnessGoodStep : Set WitnessStep :=
  Set.univ ×ˢ (Set.univ ×ˢ witnessGoodQ)

private def witnessGoodPath (t : ℕ) : Set WitnessOmega :=
  (Finset.range t : Set ℕ).pi (fun _ => witnessGoodStep)

private def witnessUnsolvedStep : Set WitnessStep :=
  Set.univ ×ˢ (({false} : Set Bool) ×ˢ Set.univ)

private def witnessUnsolvedCyl (t : ℕ) : Set WitnessOmega :=
  (Finset.range t : Set ℕ).pi (fun _ => witnessUnsolvedStep)

private lemma witnessGoodStep_measurable : MeasurableSet witnessGoodStep :=
  MeasurableSet.univ.prod (MeasurableSet.univ.prod witnessGoodQ_measurable)

private lemma witnessGoodStep_measure : witnessStepMeasure witnessGoodStep = 1 := by
  unfold witnessStepMeasure witnessGoodStep
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, witnessMuQ_goodQ]
  simp

private lemma witnessGoodPath_measurable (t : ℕ) : MeasurableSet (witnessGoodPath t) :=
  MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => witnessGoodStep_measurable)

private lemma witnessGoodPath_ae (t : ℕ) :
    ∀ᵐ ω ∂witnessMarkovMeasure, ω ∈ witnessGoodPath t := by
  rw [ae_iff]
  have h1 : witnessMarkovMeasure (witnessGoodPath t) = 1 := by
    unfold witnessMarkovMeasure witnessGoodPath
    rw [Measure.infinitePi_pi _ (fun _ _ => witnessGoodStep_measurable)]
    simp [witnessGoodStep_measure]
  have h0 : witnessMarkovMeasure (witnessGoodPath t)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (witnessGoodPath_measurable t)]
    exact h1
  simpa [Set.compl_def] using h0

private lemma witnessUnsolvedStep_measurable : MeasurableSet witnessUnsolvedStep :=
  MeasurableSet.univ.prod ((measurableSet_singleton false).prod MeasurableSet.univ)

private lemma witnessUnsolvedStep_measure :
    witnessStepMeasure witnessUnsolvedStep = ENNReal.ofReal (3 / 4) := by
  unfold witnessStepMeasure witnessUnsolvedStep
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
  unfold witnessTransCoin
  simp [Measure.dirac_apply']

private lemma witnessUnsolvedCyl_measurable (t : ℕ) : MeasurableSet (witnessUnsolvedCyl t) :=
  MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => witnessUnsolvedStep_measurable)

private lemma witnessUnsolvedCyl_measure (t : ℕ) :
    witnessMarkovMeasure (witnessUnsolvedCyl t) = ENNReal.ofReal ((3 / 4 : ℝ) ^ t) := by
  unfold witnessMarkovMeasure witnessUnsolvedCyl
  rw [Measure.infinitePi_pi _ (fun _ _ => witnessUnsolvedStep_measurable)]
  simp only [witnessUnsolvedStep_measure, Finset.prod_const, Finset.card_range]
  rw [ENNReal.ofReal_pow (by norm_num)]

private lemma witnessMarkovState_solved_iff_of_good (t : ℕ) {ω : WitnessOmega}
    (hgood : ω ∈ witnessGoodPath t) :
    solved witnessProblem (witnessMarkovState t ω) ↔ ω ∉ witnessUnsolvedCyl t := by
  induction t with
  | zero =>
    constructor
    · rintro ⟨m, hm, hterm⟩
      simp only [witnessMarkovState, initState, witnessProblem, Finset.mem_singleton,
        Set.mem_singleton_iff] at hm hterm
      subst hm
      exact absurd hterm (by decide)
    · intro hnot
      exfalso
      apply hnot
      simp [witnessUnsolvedCyl]
  | succ t ih =>
    have hgood_prev : ω ∈ witnessGoodPath t := by
      intro i hi
      exact hgood i (Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hi)))))
    have hgood_t : (ω t).2.2 ∈ witnessGoodQ := by
      have ht := hgood t (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self t)))
      exact ht.2.2
    have hih := ih hgood_prev
    have hsValid : ValidState witnessProblem (witnessMarkovState t ω) :=
      witnessMarkovState_valid t ω
    by_cases hsol : solved witnessProblem (witnessMarkovState t ω)
    · have hsol' : solved witnessProblem (witnessMarkovState (t + 1) ω) :=
        solved_mono_rrtStep witnessProblem _ _ _ hsol
      have hnot_prev : ω ∉ witnessUnsolvedCyl t := hih.mp hsol
      have hnot' : ω ∉ witnessUnsolvedCyl (t + 1) := by
        intro hmem
        apply hnot_prev
        intro i hi
        exact hmem i (Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hi)))))
      exact ⟨fun _ => hnot', fun _ => hsol'⟩
    · have h1not : (1 : Fin 2) ∉ (witnessMarkovState t ω).reached :=
        fun h1 => hsol ⟨1, h1, Set.mem_singleton 1⟩
      have hcyl_prev : ω ∈ witnessUnsolvedCyl t := not_not.mp (mt hih.mpr hsol)
      have hstep_eq : witnessMarkovState (t + 1) ω =
          rrtStep witnessProblem witnessParamsMarkov.η (witnessMarkovState t ω) 0
            (if (ω t).2.1 then witnessPt 1 else (ω t).2.2) := by
        simp [witnessMarkovState, h1not]
      by_cases hb : (ω t).2.1 = true
      · have hsol' : solved witnessProblem (witnessMarkovState (t + 1) ω) := by
          simp only [hstep_eq, hb, ↓reduceIte]
          exact witness_rrtStep_pt1_solved hsValid hsol
        have hnot' : ω ∉ witnessUnsolvedCyl (t + 1) := by
          intro hmem
          have ht := hmem t (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self t)))
          have hfalse : (ω t).2.1 = false := ht.2.1
          rw [hb] at hfalse
          exact Bool.noConfusion hfalse
        exact ⟨fun _ => hnot', fun _ => hsol'⟩
      · have hbf : (ω t).2.1 = false := Bool.eq_false_iff.mpr hb
        have hnsol' : ¬ solved witnessProblem (witnessMarkovState (t + 1) ω) := by
          rw [hstep_eq, hbf]
          exact witness_rrtStep_goodQ_unsolved hsValid hsol hgood_t
        have hcyl' : ω ∈ witnessUnsolvedCyl (t + 1) := by
          intro i hi
          have hi' : i < t + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
          · exact hcyl_prev i (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
          · exact ⟨trivial, hbf, trivial⟩
        exact ⟨fun hs' => absurd hs' hnsol', fun hnot => absurd hcyl' hnot⟩

open Classical in
private lemma witness_markov_lintegral_eq (t k : ℕ) :
    ∫⁻ ω, (stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu)^[k]
        (solvedIndicator witnessProblem) (witnessMarkovState t ω) ∂witnessMarkovMeasure =
      ENNReal.ofReal (1 - (3 / 4 : ℝ) ^ (t + k)) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (1 - (3 / 4 : ℝ) ^ k)
  have hcongr :
      (fun ω => (stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu)^[k]
        (solvedIndicator witnessProblem) (witnessMarkovState t ω)) =ᵐ[witnessMarkovMeasure]
        fun ω =>
          Set.indicator (witnessUnsolvedCyl t) (fun _ => c) ω +
          Set.indicator (witnessUnsolvedCyl t)ᶜ (fun _ => (1 : ℝ≥0∞)) ω := by
    filter_upwards [witnessGoodPath_ae t] with ω hgood
    rw [witness_stepOp_iter_eq k (witnessMarkovState_valid t ω)]
    by_cases hmem : ω ∈ witnessUnsolvedCyl t
    · have hnsol : ¬ solved witnessProblem (witnessMarkovState t ω) :=
        fun hs => ((witnessMarkovState_solved_iff_of_good t hgood).mp hs) hmem
      simp [hnsol, hmem, c]
    · have hsol : solved witnessProblem (witnessMarkovState t ω) :=
        (witnessMarkovState_solved_iff_of_good t hgood).mpr hmem
      simp [hsol, hmem]
  rw [lintegral_congr_ae hcongr]
  have hm1 : Measurable (Set.indicator (witnessUnsolvedCyl t) (fun _ => c)) :=
    measurable_const.indicator (witnessUnsolvedCyl_measurable t)
  rw [lintegral_add_left hm1,
    lintegral_indicator_const (witnessUnsolvedCyl_measurable t),
    lintegral_indicator_const (witnessUnsolvedCyl_measurable t).compl,
    one_mul, witnessUnsolvedCyl_measure t]
  have hcompl : witnessMarkovMeasure (witnessUnsolvedCyl t)ᶜ =
      ENNReal.ofReal (1 - (3 / 4 : ℝ) ^ t) := by
    rw [prob_compl_eq_one_sub (witnessUnsolvedCyl_measurable t), witnessUnsolvedCyl_measure t,
      ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (pow_nonneg (by norm_num) t)]
  rw [hcompl]
  dsimp only [c]
  have hpow_le : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow_nonneg : 0 ≤ (3 / 4 : ℝ) ^ t := pow_nonneg (by norm_num) t
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hpow_le),
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hpow_le) hpow_nonneg)
      (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))]
  congr 1
  rw [pow_add]
  ring

public section

open Classical in
/-- Non-vacuity witness for `rrt_probabilistic_completeness` and
`rrt_probabilistic_completeness_composite_robots`: there exists a non-degenerate 2-robot, 2-mode
problem (with non-terminal start mode, bounded obstacle-free workspace, and zero-measure transition
manifold) satisfying all hypotheses simultaneously, with solving probability converging to `1`. -/
theorem witness_rrt_completeness :
    ∃ (P : MRMGProblem (CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (Fin 2))
      (params : RRTParams)
      (μQ : Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : IsProbabilityMeasure μQ)
      (ν : Fin 2 → Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : ∀ m, IsProbabilityMeasure (ν m))
      (plan : RobustPlan P),
      P.mStart ∉ P.terminalModes ∧
      P.free P.mStart ≠ Set.univ ∧
      plan.K = 1 ∧
      SamplingAssumptions P plan μQ ν ∧
      Tendsto (fun n => (stepOp P params μQ ν)^[n] (solvedIndicator P) (initState P))
        atTop (nhds 1) := by
  refine ⟨witnessProblem, witnessParams, witnessMuQ, inferInstance, witnessNu,
    fun _ => inferInstance, witnessRobustPlan, ?_, ?_, rfl, witnessSamplingAssumptions, ?_⟩
  · simp [witnessProblem]
  · intro huniv
    have hmem : witnessPt 3 ∈ witnessProblem.free witnessProblem.mStart := by
      rw [huniv]; trivial
    simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq] at hmem
    have h0 := (hmem 0).2
    simp only [witnessPt, ↓reduceIte] at h0
    norm_num at h0
  · exact rrt_probabilistic_completeness_composite_robots witnessProblem witnessParams
      witnessMuQ witnessNu witnessRobustPlan witnessSamplingAssumptions

open Classical in
/-- Non-vacuity witness for `rrt_probabilistic_completeness_markov`: on the non-degenerate 2-robot,
2-mode instance (`witnessProblem`, `witnessMuQ`, `witnessNu`), there exists an unconditional
infinite-product probability space `(Ω, μ)` and Markov realization `S : ℕ → Ω → RRTState _ _`
whose transitions are genuine `rrtStep` applications, whose failure probability at every finite
iteration is strictly positive (`0 < μ {ω | ¬ solved P (S n ω)}`), which satisfies all hypotheses
of `rrt_probabilistic_completeness_markov` (including `hS0` and `hMarkov`), and whose solving
probability `μ {ω | solved P (S n ω)}` converges to `1`. -/
theorem witness_rrt_completeness_markov :
    ∃ (P : MRMGProblem (CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (Fin 2))
      (params : RRTParams)
      (μQ : Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : IsProbabilityMeasure μQ)
      (ν : Fin 2 → Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : ∀ m, IsProbabilityMeasure (ν m))
      (plan : RobustPlan P)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (S : ℕ → Ω → RRTState (CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (Fin 2)),
      P.mStart ∉ P.terminalModes ∧
      P.free P.mStart ≠ Set.univ ∧
      plan.K = 1 ∧
      SamplingAssumptions P plan μQ ν ∧
      (∀ ω, S 0 ω = initState P) ∧
      (∀ t ω, ValidState P (S t ω)) ∧
      (∀ t ω, ∃ m q, S (t + 1) ω = rrtStep P params.η (S t ω) m q) ∧
      (∀ n, 0 < μ {ω | ¬ solved P (S n ω)}) ∧
      (∀ t k : ℕ,
        ∫⁻ ω, (stepOp P params μQ ν)^[k + 1] (solvedIndicator P) (S t ω) ∂μ ≤
          ∫⁻ ω, (stepOp P params μQ ν)^[k] (solvedIndicator P) (S (t + 1) ω) ∂μ) ∧
      Tendsto (fun n => μ {ω | solved P (S n ω)}) atTop (nhds 1) := by
  have hMarkov : ∀ t k : ℕ,
      ∫⁻ ω, (stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu)^[k + 1]
          (solvedIndicator witnessProblem) (witnessMarkovState t ω) ∂witnessMarkovMeasure ≤
        ∫⁻ ω, (stepOp witnessProblem witnessParamsMarkov witnessMuQ witnessNu)^[k]
          (solvedIndicator witnessProblem)
          (witnessMarkovState (t + 1) ω) ∂witnessMarkovMeasure := by
    intro t k
    rw [witness_markov_lintegral_eq t (k + 1), witness_markov_lintegral_eq (t + 1) k]
    have hidx : t + (k + 1) = t + 1 + k := by omega
    rw [hidx]
  refine ⟨witnessProblem, witnessParamsMarkov, witnessMuQ, inferInstance, witnessNu,
    fun _ => inferInstance, witnessRobustPlan, WitnessOmega, inferInstance, witnessMarkovMeasure,
    inferInstance, witnessMarkovState, ?_, ?_, rfl, witnessSamplingAssumptions, fun _ => rfl,
    witnessMarkovState_valid, fun t ω => ⟨_, _, rfl⟩, ?_, hMarkov, ?_⟩
  · simp [witnessProblem]
  · intro huniv
    have hmem : witnessPt 3 ∈ witnessProblem.free witnessProblem.mStart := by
      rw [huniv]; trivial
    simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq] at hmem
    have h0 := (hmem 0).2
    simp only [witnessPt, ↓reduceIte] at h0
    norm_num at h0
  · intro n
    have hsub : witnessUnsolvedCyl n ∩ witnessGoodPath n ⊆
        {ω | ¬ solved witnessProblem (witnessMarkovState n ω)} := by
      intro ω ⟨hcyl, hgood⟩ hsol
      exact ((witnessMarkovState_solved_iff_of_good n hgood).mp hsol) hcyl
    have hmeas_le : witnessMarkovMeasure (witnessUnsolvedCyl n) ≤
        witnessMarkovMeasure (witnessUnsolvedCyl n ∩ witnessGoodPath n) := by
      have h0 : witnessMarkovMeasure (witnessGoodPath n)ᶜ = 0 := by
        rw [prob_compl_eq_zero_iff (witnessGoodPath_measurable n)]
        unfold witnessMarkovMeasure witnessGoodPath
        rw [Measure.infinitePi_pi _ (fun _ _ => witnessGoodStep_measurable)]
        simp [witnessGoodStep_measure]
      have hcov : witnessUnsolvedCyl n ⊆
          (witnessUnsolvedCyl n ∩ witnessGoodPath n) ∪ (witnessGoodPath n)ᶜ := by
        intro ω hω
        by_cases hg : ω ∈ witnessGoodPath n
        · exact Or.inl ⟨hω, hg⟩
        · exact Or.inr hg
      calc
        witnessMarkovMeasure (witnessUnsolvedCyl n)
            ≤ witnessMarkovMeasure
                ((witnessUnsolvedCyl n ∩ witnessGoodPath n) ∪ (witnessGoodPath n)ᶜ) :=
          measure_mono hcov
        _ ≤ witnessMarkovMeasure (witnessUnsolvedCyl n ∩ witnessGoodPath n) +
              witnessMarkovMeasure (witnessGoodPath n)ᶜ := measure_union_le _ _
        _ = witnessMarkovMeasure (witnessUnsolvedCyl n ∩ witnessGoodPath n) := by rw [h0, add_zero]
    have hpos : 0 < witnessMarkovMeasure (witnessUnsolvedCyl n) := by
      rw [witnessUnsolvedCyl_measure n]
      exact ENNReal.ofReal_pos.mpr (pow_pos (by norm_num) n)
    exact lt_of_lt_of_le (lt_of_lt_of_le hpos hmeas_le) (measure_mono hsub)
  · exact rrt_probabilistic_completeness_markov witnessProblem witnessParamsMarkov
      witnessMuQ witnessNu witnessRobustPlan witnessSamplingAssumptions
      witnessMarkovMeasure witnessMarkovState (fun _ => rfl) hMarkov

open Classical in
/-- Non-vacuity witness for `rrtStar_asymptotic_optimality` and
`rrtStar_asymptotic_optimality_infimum` on the same non-degenerate 2-robot, 2-mode instance under
the Eq. (2) regularized makespan cost `paperCostSeminorm` (`w = 1 / 10`). -/
theorem witness_rrtStar_optimality :
    ∃ (P : MRMGProblem (CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (Fin 2))
      (cost : CostSeminorm (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (params : RRTParams) (rRewire : ℝ)
      (μQ : Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : IsProbabilityMeasure μQ)
      (ν : Fin 2 → Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : ∀ m, IsProbabilityMeasure (ν m))
      (plan : RobustPolygonalPlan P),
      0 < rRewire ∧
      P.mStart ∉ P.terminalModes ∧
      plan.K = 1 ∧
      PolygonalSamplingAssumptions P plan μQ ν ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => (stepOpStar P cost params rRewire μQ ν)^[n]
            (solvedWithinInd P (plan.totalCost cost + ε)) (initStarState P))
          atTop (nhds 1) := by
  refine ⟨witnessProblem, witnessCost, witnessParams, 1 / 2, witnessMuQ, inferInstance, witnessNu,
    fun _ => inferInstance, witnessPolygonalPlan, by norm_num, ?_, rfl, witnessPolygonalSampling,
    fun ε hε => ?_⟩
  · simp [witnessProblem]
  · exact rrtStar_asymptotic_optimality witnessProblem witnessCost witnessParams (1 / 2)
      (by norm_num) witnessMuQ witnessNu witnessPolygonalPlan witnessPolygonalSampling hε

open Classical in
/-- Non-vacuity witness for `prm_probabilistic_completeness` and `prm_asymptotic_optimality`
on the same non-degenerate 2-robot, 2-mode instance (`rConn = 1 / 2`). -/
theorem witness_prm_completeness_and_optimality :
    ∃ (P : MRMGProblem (CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (Fin 2))
      (cost : CostSeminorm (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (params : RRTParams) (rConn : ℝ)
      (μQ : Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : IsProbabilityMeasure μQ)
      (ν : Fin 2 → Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : ∀ m, IsProbabilityMeasure (ν m))
      (planC : RobustPlan P) (planO : RobustPolygonalPlan P),
      0 < rConn ∧
      P.mStart ∉ P.terminalModes ∧
      SamplingAssumptions P planC μQ ν ∧
      PolygonalSamplingAssumptions P planO μQ ν ∧
      Tendsto (fun n => (stepOpPRM P params μQ ν)^[n] (roadmapSolvedInd P rConn) (initState P))
        atTop (nhds 1) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => (stepOpPRM P params μQ ν)^[n]
            (roadmapSolvedWithinInd P cost rConn (planO.totalCost cost + ε)) (initState P))
          atTop (nhds 1) := by
  refine ⟨witnessProblem, witnessCost, witnessParams, 1 / 2, witnessMuQ, inferInstance, witnessNu,
    fun _ => inferInstance, witnessRobustPlan, witnessPolygonalPlan, by norm_num, ?_,
    witnessSamplingAssumptions, witnessPolygonalSampling, ?_, fun ε hε => ?_⟩
  · simp [witnessProblem]
  · exact prm_probabilistic_completeness witnessProblem witnessParams (1 / 2) (by norm_num)
      witnessMuQ witnessNu witnessRobustPlan witnessSamplingAssumptions
  · exact prm_asymptotic_optimality witnessProblem witnessCost witnessParams (1 / 2) (by norm_num)
      witnessMuQ witnessNu witnessPolygonalPlan witnessPolygonalSampling hε

open Classical in
/-- Non-vacuity witness for Eq. (4) `revHeuristic_admissible` and `fwdHeuristic_admissible`
on a concrete 2-mode roadmap with a genuine collision-free path from `(0, 0)` in mode `0` to
`(1, 0)` in terminal mode `1`. -/
theorem witness_heuristics :
    ∃ (P : MRMGProblem (CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (Fin 2))
      (cost : CostSeminorm (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (rConn : ℝ) (V : Finset (CompositeRobotSpace (fun _ : Fin 2 => ℝ) × Fin 2))
      (qT : CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (mT : Fin 2) (C : ℝ),
      mT ∈ P.terminalModes ∧
      P.mStart ≠ mT ∧
      RoadmapPathCost P cost rConn V P.qStart P.mStart qT mT C ∧
      revHeuristic P cost V P.qStart P.mStart ≤ ENNReal.ofReal C ∧
      fwdHeuristic P cost V qT mT ≤ ENNReal.ofReal C := by
  let V : Finset (WitnessQ × Fin 2) := {(witnessPt 0, 0), (witnessPt 1, 0), (witnessPt 1, 1)}
  have hmem0 : (witnessPt 0, (0 : Fin 2)) ∈ V := by simp [V]
  have hmem1 : (witnessPt 1, (0 : Fin 2)) ∈ V := by simp [V]
  have hmem2 : (witnessPt 1, (1 : Fin 2)) ∈ V := by simp [V]
  have hlen : ‖witnessPt 1 - witnessPt 0‖ ≤ (1 : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; by_cases hi : i = 0 <;> simp [witnessPt, hi]
  have hseg : SegmentFree (witnessProblem.free 0) (witnessPt 0) (witnessPt 1) := by
    intro t ht0 ht1
    simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq]
    intro i
    by_cases hi : i = 0
    · simp only [Pi.add_apply, Pi.smul_apply, witnessPt, hi, ↓reduceIte, smul_eq_mul, mul_zero,
        mul_one, zero_add]
      constructor <;> linarith
    · simp only [Pi.add_apply, Pi.smul_apply, witnessPt, hi, ↓reduceIte, smul_eq_mul, mul_zero,
        add_zero]
      norm_num
  have hmove : RoadmapPathCost witnessProblem witnessCost 1 V
      witnessProblem.qStart witnessProblem.mStart (witnessPt 1) 0
      (0 + witnessCost.dist (witnessPt 0) (witnessPt 1)) :=
    RoadmapPathCost.move (RoadmapPathCost.refl hmem0) hmem1 hlen hseg
  have hpath : RoadmapPathCost witnessProblem witnessCost 1 V
      witnessProblem.qStart witnessProblem.mStart (witnessPt 1) 1
      (0 + witnessCost.dist (witnessPt 0) (witnessPt 1)) :=
    RoadmapPathCost.transition hmove hmem2 (by simp [witnessProblem, witnessPt])
  exact ⟨witnessProblem, witnessCost, 1, V, witnessPt 1, 1,
    0 + witnessCost.dist (witnessPt 0) (witnessPt 1), by simp [witnessProblem],
    by simp [witnessProblem], hpath,
    revHeuristic_admissible hpath (by simp [witnessProblem]),
    fwdHeuristic_admissible hpath⟩

end

end Papers.arxiv_2503_03509
