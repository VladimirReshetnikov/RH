import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPair

/-! The comparison is exact, so one can ask it to pay any larger
nominal error. For a nonempty matrix this increases the solver
denominator beyond that error and leaves the price unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryDistances rowDistances entry_distance_at subst_entryDistances)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_radius_mono)
open RationalMonicExactEmbeddingCap (stageDenominator)
open TerminalCrossCertificate (Witness)
open TerminalCrossEntries (allowance entries charge)
open TerminalCrossGrid (table comparisons)

namespace TerminalCrossReserve

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem positive (k A : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le one (sensitivity k A) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _
    (Common.one_le_mul _ _ (pw_one_le Common.one_le_two k) (GammaEulerMesh.factorial_positive k)) hk)
    (pw_one_le (le_add_left one A) _)

theorem paid (F G P Q m U V A k d E Y Z : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) :
    let K := charge F m A k d E
    let B := TerminalCrossCoprime.budget F m Y Z K
    let t := TerminalCrossEmbeddings.query F G m U V B K
    Γ ⊢[PRAAx] le E (stageDenominator F G P Q m U V K t) := by
  intro K B t
  have pos := TerminalCrossCoprime.positive (Γ := Γ) F m Y Z K
  have first : Γ ⊢[PRAAx] le E K := by
    unfold K charge TerminalCrossRemainder.error
    exact le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right E (positive _ _ hk)))
      (le_add_left _ _)
  have second : Γ ⊢[PRAAx] le K (K*B) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left K pos)
  exact le_trans first (le_trans second (le_trans (le_add_right _ _)
    (le_trans (TerminalCrossEmbeddings.paid _ _ _ _ _ _ _) (allowance _ _ _ _ _ _ _ _ _))))

theorem widen (T c b N k m A X t E : PTm n) (h : Γ ⊢[PRAAx] entries T c b N k m A X zero t) :
    Γ ⊢[PRAAx] entries T c b N k m A X E t := by
  unfold entries
  ipra_enter [hi]
  have row := h.allOpen.wk.impE hi
  unfold entryDistances rowDistances
  ipra_enter [hj,hl] with [row] using [subst_entryDistances,subst_unit]
  have small := entry_distance_at _ _ _ _ _ _ _ row hj hl
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _)
    (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)) small

#print axioms paid
#print axioms widen

end TerminalCrossReserve

namespace TerminalCrossPair.Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def reserve (L : PTm 1) : Witness := { a.basis with E := L }

def denominatorAt (r : PTm 1) (b : ZT 1) (L : PTm 1) :=
  let z := a.model.norm.ceiling r b
  let w := a.model.sample (a.reserve L)
  let K := a.model.error w
  stageDenominator z.F z.G w.P w.Q a.degree z.top z.bottom K (z.sampleClock (z.margin w.U w.V K) K)

def samplesAt (r : PTm 1) (b : ZT 1) (L : PTm 1) :=
  GaussianExactMonicSampleBounds.samples (RationalMonicExactEmbeddingCap.polynomial a.model.norm.F a.degree)
    a.degree (a.denominatorAt r b L)

def witnessAt (r : PTm 1) (b : ZT 1) (L : PTm 1) : Witness :=
  { a.reserve L with T := table a.P a.Q a.d a.h a.k (a.samplesAt r b L) a.degree }

theorem paid (r : PTm 1) (b : ZT 1) (L : PTm 1) (hk : Γ ⊢[PRAAx] le one a.k) :
    Γ ⊢[PRAAx] le L (a.denominatorAt r b L) := by
  let z := a.model.norm.ceiling r b
  let w := a.model.sample (a.reserve L)
  exact TerminalCrossReserve.paid z.F z.G w.P w.Q a.degree z.top z.bottom a.model.matrix a.k
    (a.d+a.d) L w.U w.V hk

theorem reserved (r : PTm 1) (b : ZT 1) (p L : PTm 1)
    (hh : Γ ⊢[PRAAx] le one a.h) (hr : Γ ⊢[PRAAx] le r a.k)
    (test : Γ ⊢[PRAAx] TerminalCrossTest.table (a.witnessAt r b L).T
      a.h one one a.k r a.denominator p a.degree (a.selected r b) a.e) :
    Γ ⊢[PRAAx] a.model.observations (a.model.fullPrice (a.witnessAt r b L) r b) r b := by
  let z := a.model.norm.ceiling r b
  let w := a.model.sample (a.reserve L)
  let K := a.model.error w
  let t := z.sampleClock (z.margin w.U w.V K) K
  have near := comparisons (Γ := Γ) a.P a.Q a.d a.h a.k (a.samplesAt r b L) a.degree t
  refine a.model.observed _ _ p _ ?_
  exact .andI (le_refl one) (.andI hh (.andI hr (.andI test
    (TerminalCrossReserve.widen _ _ _ _ _ _ _ _ _ L near))))

#print axioms paid
#print axioms reserved

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
