import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousExpansion
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality

/-! Read a finite power series in ascending order from a body of
coefficients. Reversing that body gives the ordinary Horner buffer. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power subst_power)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seriesEntry (f : PTm 2) : PTm 2 :=
  qmul (inst2 f (var 0) (fstT (var 1))) (power (sndT (var 1)) (var 0))

def seriesValue (f : PTm 2) (M x z : PTm n) :=
  GaussianRationalFiniteSum.sum (seriesEntry f) M (pairT x z)
ipra_subst seriesValue [GaussianRationalFiniteSum.subst_sum]

theorem series_entry_at (f : PTm 2) (x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (seriesEntry f) i (pairT x z) ≐ qmul (inst2 f i x) (power z i) := by
  ipra_eval [seriesEntry,subst_inst2,subst_qmul,subst_power]
  exact qmul_congr (congrInst2 f (.eqRefl _) (fst_pair _ _)) (.eqRefl _)

def descendingBody (f : PTm 2) : PTm 2 :=
  inst2 f (monus (fstT (var 1)) (var 0)) (sndT (var 1))

def seriesBuffer (f : PTm 2) (D x : PTm n) :=
  sequence (descendingBody f) (succ D) (pairT D x)
ipra_subst seriesBuffer [subst_sequence]

theorem series_buffer_length (f : PTm 2) (D x : PTm n) :
    Γ ⊢[PRAAx] length (seriesBuffer f D x) ≐ succ D := sequence_length _ _ _

theorem series_buffer_read (f : PTm 2) (D x i : PTm n) (hi : Γ ⊢[PRAAx] le i D) :
    Γ ⊢[PRAAx] entry (seriesBuffer f D x) (monus D i) ≐ inst2 f i x := by
  have h := Common.succ_le_succ (Γ := Γ) (Common.monus_le_self D i)
  refine (sequence_decode (descendingBody f) h).eqTrans ?_
  refine Prf.eqTrans ?_ (congrInst2 f (Common.monus_monus_of_le hi) (.eqRefl _))
  ipra_eval [descendingBody,subst_inst2]
  exact congrInst2 f (congrMonus (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

theorem series_buffer_value (f : PTm 2) (D x z : PTm n) :
    Γ ⊢[PRAAx] evaluate (seriesBuffer f D x) z ≐ seriesValue f (succ D) x z := by
  refine (GaussianBivariatePowerExpansion.evaluate_power_sum _ _ _ (series_buffer_length _ _ _)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [GaussianRationalPowerExpansion.subst_data,subst_seriesBuffer,subst_pairT]
  refine (GaussianRationalPowerExpansion.term_body_at _ _ _ _).eqTrans ?_
  exact (qmul_congr (series_buffer_read _ _ _ _ ((succ_monus_succ _ _).eqSymm.eqTrans hi))
    (.eqRefl _)).eqTrans (series_entry_at _ _ _ _).eqSymm

#print axioms series_entry_at
#print axioms series_buffer_length
#print axioms series_buffer_read
#print axioms series_buffer_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
