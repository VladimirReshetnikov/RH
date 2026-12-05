import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLocalPolynomialFold
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail

/-! Fold coefficient bounds over the actual fixed-width chart rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalCoefficientFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialBuffers (added_lookup zeros_lookup)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open PrimeRemainderLocalPolynomialFold (fold fold_zero fold_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def coefficientBody : PTm 2 := entry (entry (fstT (var 1)) (var 0)) (sndT (var 1))

private theorem coefficient_body_at (T k i : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficientBody i (pairT T k) ≐ entry (entry T i) k := by
  simp only [coefficientBody, inst2, subst_entry, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val]
  exact entry_congr (entry_congr (fst_pair T k) (.eqRefl i)) (snd_pair T k)

private theorem fold_coefficient (T L N k : PTm n) (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] entry (fold T L N) k ≐ sum coefficientBody N (pairT T k) := by
  let P : Fm PTm (n+1) :=
    entry (fold (Syn.shift T) (Syn.shift L) (var 0)) (Syn.shift k) ≐
      sum coefficientBody (var 0) (pairT (Syn.shift T) (Syn.shift k))
  ipra_qfind_at N with P [P]
  · exact (entry_congr (fold_zero T L) (.eqRefl k)).eqTrans
      ((zeros_lookup L k hk).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm)
  · ipra_step [ih] with [hk] using [P]
    let T' := Syn.shift T
    let L' := Syn.shift L
    let k' := Syn.shift k
    let i : PTm (n+1) := var 0
    let Δ := P :: Γ.map Fm.shift
    have next := (entry_congr (fold_succ T' L' i) (.eqRefl k')).eqTrans
      (added_lookup (fold T' L' i) (entry T' i) L' k' hk)
    have last := (GaussianRationalFiniteSum.sum_succ (Γ := Δ) coefficientBody i (pairT T' k')).eqTrans
      (qadd_congr (.eqRefl _) (coefficient_body_at T' k' i))
    exact next.eqTrans ((qadd_congr ih (.eqRefl _)).eqTrans last.eqSymm)

def coefficientRows (T N k C : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ bounded (entry (entry (Syn.shift T) (var 0)) (Syn.shift k)) (Syn.shift C) one)

ipra_subst coefficientRows [Syn.subst_shift,Syn.shift_subst]

private theorem row_at (T N k C i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (rows : Γ ⊢[PRAAx] coefficientRows T N k C) :
    Γ ⊢[PRAAx] bounded (entry (entry T i) k) C one := by
  ipra_elim rows at i with [hi] using [coefficientRows]

/-- The same coefficient cap at every live chart row is multiplied
by the actual number of rows on the original fixed-width fold. -/
theorem fold_coefficient_bound (T L N k C : PTm n) (hk : Γ ⊢[PRAAx] lt k L)
    (rows : Γ ⊢[PRAAx] coefficientRows T N k C) :
    Γ ⊢[PRAAx] bounded (entry (fold T L N) k) (N*C) one := by
  have total := GaussianScalarExponentialProductTail.sum_bound (Γ := Γ)
    coefficientBody N (pairT T k) C one (le_refl one) (by
      ipra_enter [hi] with [rows]
      let i : PTm (n+1) := var 0
      let T' := Syn.shift T
      let k' := Syn.shift k
      have bound := row_at T' (Syn.shift N) k' (Syn.shift C) i hi rows
      exact bound_congr (coefficient_body_at T' k' i).eqSymm (.eqRefl _) (.eqRefl _) bound)
  exact bound_congr (fold_coefficient T L N k hk).eqSymm (.eqRefl _) (.eqRefl _) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalCoefficientFold
