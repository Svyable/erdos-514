module

public import Erdos514.ArcTimeReparam

/-! Global escape from finite, quantitatively short ascent arcs.
This closes the remaining geometric assembly obligations separately from
the still unproved analytic existence of the short ascent arcs. -/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace Erdos514.ArcTime

/-- Variation is invariant under translation of the real parameter. -/
theorem variation_translate (p : ℝ → ℂ) (c a b : ℝ) :
    eVariationOn (fun t => p (t-c)) (Icc a b) =
      eVariationOn p (Icc (a-c) (b-c)) := by
  let φ : ℝ → ℝ := fun t => t-c
  have hm : Monotone φ := fun x y hxy => sub_le_sub_right hxy c
  have hi : φ '' Icc a b = Icc (a-c) (b-c) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨sub_le_sub_right hy.1 c, sub_le_sub_right hy.2 c⟩
    · intro hx
      refine ⟨x+c, ⟨?_, ?_⟩, ?_⟩
      · linarith [hx.1]
      · linarith [hx.2]
      · dsimp [φ]; ring
  change eVariationOn (p ∘ φ) (Icc a b) = _
  rw [eVariationOn.comp_eq_of_monotoneOn p φ hm.monotoneOn, hi]

/-- The finite accumulated-variation clock dominates the distance
between the endpoints. In particular, distinct endpoints have
strictly positive duration. -/
theorem endpoint_dist_le_clock {p : ℝ → ℂ}
    (hp : BoundedVariationOn p (Icc 0 1)) :
    dist (p 0) (p 1) ≤ variationClock p 1 := by
  have h := eVariationOn.edist_le p
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hh := ENNReal.toReal_mono hp h
  simpa [variationClock, edist_dist, ENNReal.toReal_ofReal, dist_nonneg] using hh

/-- A finite ascent arc, with its original continuous rectifiable
parametrization. All points on it satisfy the lower modulus bound. -/
structure FiniteAscent (f : ℂ → ℂ) (a : ℂ) (s t : ℝ) where
  path : ℝ → ℂ
  continuous : ContinuousOn path (Icc 0 1)
  finite : BoundedVariationOn path (Icc 0 1)
  start : path 0 = a
  finish : ‖f (path 1)‖ = Real.exp t
  lower : ∀ u ∈ Icc (0 : ℝ) 1, Real.exp (s/2) ≤ ‖f (path u)‖

/-- The genuinely analytic short-ascent statement remaining for
the local-to-global argument. This is an explicit proposition, NOT
an axiom or a theorem asserted without proof. The outside witness
gives the required quantitative distance bound. -/
def UniformShortAscent : Prop :=
  ∃ b C : ℝ, 1 < b ∧ 0 ≤ C ∧
    ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ (a z : ℂ) (s t : ℝ),
      0 < s → s < t → t ≤ b*s →
      ‖f a‖ = Real.exp s → Real.exp t ≤ ‖f z‖ →
      ∃ p : FiniteAscent f a s t,
        variationClock p.path 1 ≤ C * (‖a‖ + ‖z‖)

/-- Global assembly from an already chosen rectifiable ascent sequence.
Neither positivity nor divergence of the total clock is assumed:
both follow from strictly increasing, divergent endpoint levels. -/
theorem time_power_of_finite_ascents {f : ℂ → ℂ}
    (hf : Continuous f) {N : ℕ} {b C : ℝ}
    (hb : 1 < b) (hC : 0 ≤ C)
    (hlevel : ∀ n, squareLevel N (n+1) ≤ b*squareLevel N n)
    (a : ℕ → ℂ) (ha : ∀ n, ‖f (a n)‖ = Real.exp (squareLevel N n))
    (p : ∀ n, FiniteAscent f (a n) (squareLevel N n) (squareLevel N (n+1)))
    (hjoin : ∀ n, (p n).path 1 = a (n+1))
    (R : ℕ → ℝ)
    (hR0 : ∀ n, 0 ≤ R n)
    (hR : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, R n ≤ Real.exp (η*squareLevel N n))
    (hlen : ∀ n, variationClock (p n).path 1 ≤ C*(‖a n‖+R n)) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ PathLength.IsArcLengthParam γ ∧
      PathLength.TimePowerGrowth f γ := by
  classical
  let L : ℕ → ℝ := fun n => variationClock (p n).path 1
  let S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, L i
  have hS0 : S 0 = 0 := by simp [S]
  have hSstep (n : ℕ) : S (n+1) = S n + L n := by simp [S, Finset.sum_range_succ]
  have hdist (n : ℕ) : dist (a n) (a (n+1)) ≤ L n := by
    simpa only [(p n).start, hjoin n] using endpoint_dist_le_clock (p n).finite
  have hstrict (n : ℕ) : squareLevel N n < squareLevel N (n+1) := by
    unfold squareLevel
    push_cast
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hN : 0 ≤ (N : ℝ) := by positivity
    nlinarith
  have hLp (n : ℕ) : 0 < L n := by
    have hne : a n ≠ a (n+1) := by
      intro he
      have hh := Real.exp_lt_exp.mpr (hstrict n)
      rw [← ha n, ← ha (n+1), he] at hh
      exact (lt_irrefl _) hh
    exact (dist_pos.mpr hne).trans_le (hdist n)
  have hSm : StrictMono S := strictMono_nat_of_lt_succ fun n => by
    rw [hSstep]
    linarith [hLp n]
  have hnorm : ∀ n, ‖a n‖ ≤ ‖a 0‖+S n := by
    intro n
    induction n with
    | zero => simp [hS0]
    | succ n ih =>
      have htriangle : ‖a (n+1)‖ ≤ ‖a n‖+L n := by
        calc
          ‖a (n+1)‖ = ‖a (n+1)-a n+a n‖ := by congr 1; abel
          _ ≤ ‖a (n+1)-a n‖+‖a n‖ := norm_add_le _ _
          _ ≤ ‖a n‖+L n := by
            rw [← dist_eq_norm, dist_comm (a (n+1)) (a n)]
            linarith [hdist n]
      rw [hSstep]
      linarith
  have hva : Tendsto (fun n : ℕ => ‖f (a n)‖) atTop atTop := by
    exact (Real.tendsto_exp_atTop.comp (squareLevel_tendsto N)).congr
      (fun n => (ha n).symm)
  have hSa : Tendsto S atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) (B+‖a 0‖)).exists_bound_of_continuousOn
      hf.continuousOn
    filter_upwards [hva.eventually_gt_atTop K] with n hn
    by_contra hnot
    have ham : a n ∈ Metric.closedBall (0 : ℂ) (B+‖a 0‖) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hnorm n, lt_of_not_ge hnot]
    exact (not_le.mpr hn) (hK _ ham)
  let A := ‖a 0‖+1
  let T : ℕ → ℝ := fun n => S n+A
  have hTstep (n : ℕ) : T (n+1) ≤ (1+C)*T n+C*R n := by
    have hlen' := hlen n
    change L n ≤ C*(‖a n‖+R n) at hlen'
    have hbound : L n ≤ C*(T n+R n) :=
      hlen'.trans (mul_le_mul_of_nonneg_left (by dsimp [T,A]; linarith [hnorm n]) hC)
    dsimp [T] at *
    rw [hSstep]
    linarith
  have hT := squareLevel_recurrence_subexp N (A := 1+C) (C := C)
    (by linarith) hC hb hlevel hR hTstep
  have hclock : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      S (n+1) ≤ Real.exp (η*squareLevel N n) := by
    intro η hη
    filter_upwards [hT η hη] with n hn
    have hA : 0 ≤ A := by dsimp [A]; positivity
    exact (le_add_of_nonneg_right hA : S (n+1) ≤ T (n+1)).trans hn
  have hrep : ∀ n, ∃ q : ℝ → ℂ, q 0 = (p n).path 0 ∧ q (L n) = (p n).path 1 ∧
      (∀ t ∈ Icc 0 (L n), q t ∈ (p n).path '' Icc 0 1) ∧
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L n →
        eVariationOn q (Icc u v) = ENNReal.ofReal (v-u) :=
    fun n => exists_arclength_reparam (p n).finite (p n).continuous
  choose q hq0 hq1 hqr hqv using hrep
  let σ : ℕ → ℝ → ℂ := fun n t => q n (t-S n)
  have hj (n : ℕ) : σ n (S (n+1)) = σ (n+1) (S (n+1)) := by
    dsimp [σ]
    rw [show S (n+1)-S n = L n by rw [hSstep]; ring, sub_self, hq1, hq0,
      hjoin n, (p (n+1)).start]
  have hl (n : ℕ) (u v : ℝ) (hu : S n ≤ u) (huv : u ≤ v) (hv : v ≤ S (n+1)) :
      eVariationOn (σ n) (Icc u v) = ENNReal.ofReal (v-u) := by
    dsimp [σ]
    rw [variation_translate, hqv n (u-S n) (v-S n) (sub_nonneg.mpr hu)
      (sub_le_sub_right huv _) (by rw [hSstep] at hv; linarith)]
    congr 1
    ring
  have hvalue (n : ℕ) (t : ℝ) (ht : t ∈ Icc (S n) (S (n+1))) :
      Real.exp ((1/2:ℝ)*squareLevel N n) ≤ ‖f (σ n t)‖ := by
    have ht' : t-S n ∈ Icc 0 (L n) := ⟨sub_nonneg.mpr ht.1, by
      have hh := ht.2
      rw [hSstep] at hh
      linarith⟩
    obtain ⟨u, hu, he⟩ := hqr n (t-S n) ht'
    have h := (p n).lower u hu
    change (p n).path u = σ n t at he
    rw [he] at h
    convert h using 2 <;> ring
  exact assemble_time_power hS0 hSm hSa (fun n => (squareLevel_pos N n).le)
    (by norm_num : (0:ℝ)<1/2) hclock σ hj hl hvalue

end Erdos514.ArcTime
