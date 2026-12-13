import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairCalibration

/-! Read a list of proposed endomorphisms at one embedding.
The enclosing disk is computed from the field and the list of
rational coefficients. The test that the proposed substitutions
preserve the monic polynomial is entirely algebraic. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalConjugation (point point_bound subst_point)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open TerminalGeneratorReadback (value subst_value)
open TerminalLatticeSource (radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def endomorphisms (F L m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  preserves (Syn.shift F) (entry (Syn.shift L) (var 0)) (Syn.shift m))

private def imageBody : PTm 2 :=
  point (value (entry (fstT (var 1)) (var 0)) (fstT (sndT (var 1))) (sndT (sndT (var 1))))

def candidates (L m z : PTm n) := sequence imageBody m (pairT L (pairT m z))

def disk (F L m : PTm n) := radius F m + limit F m L

ipra_subst endomorphisms [subst_preserves,subst_entry,Syn.subst_shift,Syn.shift_subst]
ipra_subst candidates
ipra_subst disk [subst_limit]

theorem at_index (F L m j : PTm n) (h : Γ ⊢[PRAAx] endomorphisms F L m)
    (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] preserves F (entry L j) m := by
  ipra_elim h at j with [hj] using [endomorphisms,subst_preserves]

theorem candidate (L m z j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (candidates L m z) j ≐ point (value (entry L j) m z) := by
  refine (sequence_decode imageBody (x := pairT L (pairT m z)) hj).eqTrans ?_
  ipra_eval [imageBody,subst_point,subst_value]

theorem candidate_bound (F L m u i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hL : Γ ⊢[PRAAx] length L ≐ m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] bounded (entry (candidates L m (root F m u i)) j) (disk F L m) one := by
  have hm := le_trans (Common.one_le_succ _) hi
  have h := lt_of_lt_of_le (lt_congr (.eqRefl _) hL.eqSymm hj) (le_succ_self _)
  have b := bounded_radius_mono_one (limit_at F m L j h) (height_at F (entry L j) m u i hm rank hi)
  have e := unscaled (TerminalLatticeSource.observed F m u) (entry L j) m
    (TerminalLatticeCyclic.scale F (entry L j) m) i (TerminalLatticeCyclic.scale_positive _ _ _) hi
  exact bound_congr (candidate _ _ _ _ hj).eqSymm (.eqRefl _) (.eqRefl _)
    (point_bound _ _ _ (le_refl _) (bound_congr e (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (le_add_left _ _) b)))

#print axioms at_index
#print axioms candidate
#print axioms candidate_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
