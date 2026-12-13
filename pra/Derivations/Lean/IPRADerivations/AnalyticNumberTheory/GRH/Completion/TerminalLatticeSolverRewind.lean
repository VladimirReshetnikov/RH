import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSolverSeed

/-! A skipped pivot retains the previous real part. A pivot update
either retains it or writes a new canonical product. This invariant
holds at every stage of backward elimination. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSolver

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (guard_congr)
open RationalNormalForm (wellFormed subst_wellFormed)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalRowSpanRewind (backward rewind rewind_zero rewind_succ subst_rewind)
open GaussianRationalRowSpanPivotTransfer (transfer transfer_lookup)
open GaussianRationalFullReducedSpan (weights weights_lookup)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianRationalPivotSearch (flag_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem change_vector {u v i : PTm n} (e : Γ ⊢[PRAAx] u ≐ v)
    (h : Γ ⊢[PRAAx] good v i) : Γ ⊢[PRAAx] good u i :=
  guard_congr (congrFst (entry_congr e (.eqRefl i))) h

private theorem pivot (A m u j k i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] good u i) : Γ ⊢[PRAAx] good (transfer A m u j k) i := by
  refine guard_congr (congrFst (transfer_lookup _ _ _ _ _ _ hi)) ?_
  ipra_by_cases e : i ≐ j with *
  · exact guard_congr (congrFst (sel_one (eqb_of_eq e))) (qmul_canonical _ _).andE₂.andE₁
  · exact guard_congr (congrFst (sel_zero (eqb_of_ne e))) h

private theorem step (A m u k i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] good u i) : Γ ⊢[PRAAx] good (backward A m m k u) i := by
  unfold backward
  ipra_rcases flag_cases (GaussianRationalEliminationLoop.matrix A m m k) m
    (GaussianRationalEliminationLoop.history A m m k) k k as e | e with [h,hi]
  · exact change_vector (sel_zero e) h
  · exact change_vector (sel_one e) (pivot _ _ _ _ _ _ hi h)

theorem rewound (A m u t i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (h : Γ ⊢[PRAAx] good u i) :
    Γ ⊢[PRAAx] good (rewind A m m m u t) i := by
  ipra_induct_upto t (by exact ⟨trivial,⟨⟨trivial,trivial⟩,trivial⟩⟩) using [subst_rewind,subst_good]
  · exact change_vector (rewind_zero _ _ _ _ _) h
  · ipra_step [ih,_ht] with [hi] using [subst_rewind,subst_good]
    exact change_vector (rewind_succ _ _ _ _ _ _) (step _ _ _ _ _ hi ih)

#print axioms rewound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSolver
