module

public import Erdos514.SynchronizedBarriers

/-!
# Transport across intermediate barrier classes

This separates the two logical directions of the sharp threshold argument.
The lower bound needs only the particular catalog curves; the upper
obstruction works for every compact enclosing separator. Thus an
intermediate class containing those curves and consisting of enclosing
separators has the same two cardinal thresholds.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal BigOperators
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.SynchronizedBarriers

open DominatingThreshold GrowthThreshold SimultaneousTukey
open SectorSpikes LocalizedEnvelope ArcRotation ArcTime GrowthJumps

def FiniteSyncIn (P : Set ℂ → Prop) {ι : Type} (F : ι → ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ s : Finset ι, ∀ R ε : ℝ, 0 < ε →
    ∃ Γ : Set ℂ, P Γ ∧ R ≤ innerRadius Γ ∧
      ∀ i ∈ s, ∀ z ∈ Γ,
        0 < F i (maxModulus f ‖z‖) ∧
          ‖f z‖ / F i (maxModulus f ‖z‖) ≤ ε

def CommonSeqIn (P : Set ℂ → Prop) {ι : Type} (F : ι → ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ Γ : ℕ → Set ℂ,
    (∀ n, P (Γ n)) ∧
    Tendsto (fun n => innerRadius (Γ n)) atTop atTop ∧
    ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ Γ n,
      0 < F i (maxModulus f ‖z‖) ∧
        ‖f z‖ / F i (maxModulus f ‖z‖) ≤ ε


theorem finiteSyncIn_of_lt_d {P : Set ℂ → Prop}
    (hcurve : ∀ n m : ℕ, n < m → P (barrierCurve n m)) {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop)
    (hsmall : Cardinal.mk ι < dominatingNumber) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧ FiniteSyncIn P F f := by
  obtain ⟨g, hg, hgrow, hfreq⟩ := exists_frequent_envelope F hF hsmall
  refine ⟨(catalogFamily g).sum, (catalog_witness g).1, (catalog_witness g).2.1, ?_⟩
  intro s R ε hε
  obtain ⟨N, hNR, hNε⟩ := exists_large_index (R := R) hε
  have hfreqN : ∃ᶠ n in atTop, GoodIndex F hF s g n := hfreq s
  obtain ⟨n, hngood, hnN⟩ := (hfreqN.and_eventually (eventually_ge_atTop N)).exists
  obtain ⟨m, hmgood, hmn⟩ := (hfreqN.and_eventually (eventually_gt_atTop n)).exists
  refine ⟨barrierCurve n m, hcurve n m hmn, ?_, ?_⟩
  · rw [innerRadius_barrierCurve hmn]
    exact hNR.trans (radius_le_radius hnN)
  · intro i hi z hz
    have hq := barrier_quotient_le hg hgrow hmn hngood hmgood hi hz
    refine ⟨hq.1, hq.2.trans ?_⟩
    exact (rate_anti hnN).trans hNε


theorem commonSeqIn_of_lt_b {P : Set ℂ → Prop}
    (hcurve : ∀ n m : ℕ, n < m → P (barrierCurve n m)) {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop)
    (hsmall : Cardinal.mk ι < boundingNumber) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧ CommonSeqIn P F f := by
  obtain ⟨g, hg, hgrow, hev⟩ := exists_eventual_envelope F hF hsmall
  refine ⟨(catalogFamily g).sum, (catalog_witness g).1, (catalog_witness g).2.1, ?_⟩
  let Γ : ℕ → Set ℂ := fun n => barrierCurve n (n + 1)
  refine ⟨Γ, fun n => hcurve n (n + 1) (Nat.lt_succ_self n), ?_, ?_⟩
  · have : (fun n => innerRadius (Γ n)) = radius := by
      funext n
      exact innerRadius_barrierCurve (Nat.lt_succ_self n)
    rw [this]
    unfold radius
    exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  · intro i ε hε
    have hsing : ∀ᶠ n in atTop, GoodIndex F hF {i} g n := by
      have h := hev {i}
      rw [eventually_atTop] at h ⊢
      obtain ⟨K, hK⟩ := h
      refine ⟨K, fun n hn => ?_⟩
      exact hK (n + 1) (by omega)
    have hsing' : ∀ᶠ n in atTop, GoodIndex F hF {i} g (n + 1) :=
      (tendsto_add_atTop_nat 1).eventually hsing
    have hrate : ∀ᶠ n in atTop, rate n ≤ ε :=
      rate_tendsto.eventually (ge_mem_nhds hε)
    filter_upwards [hsing, hsing', hrate] with n hn hn1 hρε z hz
    have hq := barrier_quotient_le hg hgrow (Nat.lt_succ_self n) hn hn1
      (Finset.mem_singleton_self i) hz
    exact ⟨hq.1, hq.2.trans hρε⟩


/-- The restricted finite property implies the original compact-separator property. -/
theorem finiteSync_of_finiteSyncIn {P : Set ℂ → Prop}
    (hP : ∀ Γ, P Γ → EnclosingBarrier Γ)
    {ι : Type} {F : ι → ℝ → ℝ} {f : ℂ → ℂ}
    (h : FiniteSyncIn P F f) : FiniteSync F f := by
  intro s R ε hε
  obtain ⟨Γ, hΓ, hR, hs⟩ := h s R ε hε
  exact ⟨Γ, hP Γ hΓ, hR, hs⟩

/-- The restricted sequence property implies the original compact-separator property. -/
theorem commonSeq_of_commonSeqIn {P : Set ℂ → Prop}
    (hP : ∀ Γ, P Γ → EnclosingBarrier Γ)
    {ι : Type} {F : ι → ℝ → ℝ} {f : ℂ → ℂ}
    (h : CommonSeqIn P F f) : CommonSeq F f := by
  obtain ⟨Γ, hΓ, hR, hs⟩ := h
  exact ⟨Γ, fun n => hP (Γ n) (hΓ n), hR, hs⟩

def SeqObstructsIn (P : Set ℂ → Prop) (c : Cardinal.{0}) : Prop :=
  ∃ F : c.out → ℝ → ℝ, (∀ i, Tendsto (F i) atTop atTop) ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f → ¬ CommonSeqIn P F f

def FinObstructsIn (P : Set ℂ → Prop) (c : Cardinal.{0}) : Prop :=
  ∃ F : c.out → ℝ → ℝ, (∀ i, Tendsto (F i) atTop atTop) ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f → ¬ FiniteSyncIn P F f

noncomputable def seqBarrierNumberIn (P : Set ℂ → Prop) : Cardinal.{0} :=
  sInf {c | SeqObstructsIn P c}

noncomputable def finBarrierNumberIn (P : Set ℂ → Prop) : Cardinal.{0} :=
  sInf {c | FinObstructsIn P c}

/-- Sharp thresholds for every intermediate class, without asserting any
converse from compact enclosure to geometric simplicity. -/
theorem barrier_class_thresholds {P : Set ℂ → Prop}
    (hcurve : ∀ n m : ℕ, n < m → P (barrierCurve n m))
    (hP : ∀ Γ, P Γ → EnclosingBarrier Γ) :
    seqBarrierNumberIn P = boundingNumber ∧ finBarrierNumberIn P = dominatingNumber := by
  have hseq : SeqObstructsIn P boundingNumber := by
    obtain ⟨F, hF, ho⟩ := seqObstructs_boundingNumber
    exact ⟨F, hF, fun f hf ht hs => ho f hf ht (commonSeq_of_commonSeqIn hP hs)⟩
  have hfin : FinObstructsIn P dominatingNumber := by
    obtain ⟨F, hF, ho⟩ := finObstructs_dominatingNumber
    exact ⟨F, hF, fun f hf ht hs => ho f hf ht (finiteSync_of_finiteSyncIn hP hs)⟩
  constructor
  · apply le_antisymm
    · exact csInf_le' hseq
    · refine le_csInf ⟨boundingNumber, hseq⟩ ?_
      intro c hc
      apply le_of_not_gt
      intro hlt
      obtain ⟨F, hF, ho⟩ := hc
      have hmk : Cardinal.mk c.out < boundingNumber := by simpa [Cardinal.mk_out] using hlt
      obtain ⟨f, hf, ht, hs⟩ := commonSeqIn_of_lt_b hcurve F hF hmk
      exact ho f hf ht hs
  · apply le_antisymm
    · exact csInf_le' hfin
    · refine le_csInf ⟨dominatingNumber, hfin⟩ ?_
      intro c hc
      apply le_of_not_gt
      intro hlt
      obtain ⟨F, hF, ho⟩ := hc
      have hmk : Cardinal.mk c.out < dominatingNumber := by simpa [Cardinal.mk_out] using hlt
      obtain ⟨f, hf, ht, hs⟩ := finiteSyncIn_of_lt_d hcurve F hF hmk
      exact ho f hf ht hs

end Erdos514.SynchronizedBarriers
