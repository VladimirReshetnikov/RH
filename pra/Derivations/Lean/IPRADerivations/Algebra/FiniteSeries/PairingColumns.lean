import IPRADerivations.Algebra.FiniteSeries.PairingRows
import IPRADerivations.Algebra.FiniteSeries.SumTranspose

/-! # Evaluate a Frobenius pairing by the resolved columns -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem pairing_column (p F R S N t M Z W e m u : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] jetMul p F R S N (jetPower p F R S N (entry Z u) (pw p e))
      (resolvedForm p F R S N t M Z W e m u) ≐
        jetSum (transposeBody pairingCell) p F N m (pairT u (pairingData p F R S N t M Z W e)) := by
  refine jet_sum_product contributionBody _ _ _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [_hh] using [subst_jetPower,subst_entry,pw,subst_pairingData]
  refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) (contribution_at _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (pairing_cell_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm.eqTrans (transpose_at _ _ _ _).eqSymm

/-- After the interchange the term indexed by u is Zᵤ^(p^e) times
the resolved linear form for u. The target program can choose any
representation of this product. -/
theorem pairing_columns [ModularCoefficients] (g : PTm 2) (p F R S N t M Z W e m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (col : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetMul (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (jetPower (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
          (entry (Syn.shift Z) (var 0)) (pw (Syn.shift p) (Syn.shift e)))
        (resolvedForm (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
          (Syn.shift t) (Syn.shift M) (Syn.shift Z) (Syn.shift W) (Syn.shift e) (Syn.shift m) (var 0)) ≐ inst2 g (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] formPairing p F R S N t M Z W e m ≐ jetSum g p F N t x := by
  have pos := le_trans Common.one_le_two hp.andE₁
  refine (pairing_rows _ _ _ _ _ _ _ _ _ _ _ hp hF hR).eqTrans
    ((nested_transpose _ _ _ _ _ _ _ pos).eqTrans ?_)
  apply Prf.eqSymm
  refine nested_sum_of_rows _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hu] with [pos] using [subst_pairingData]
  exact (col.allOpen.wk.impE hu).eqSymm.eqTrans (pairing_column _ _ _ _ _ _ _ _ _ _ _ _ pos)

#print axioms pairing_column
#print axioms pairing_columns

end LeanProofs.IPRA.Algebra.FiniteSeries
