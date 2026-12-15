import IPRADerivations.Algebra.DividedPowers.SignedColumnResidue
import IPRADerivations.Algebra.DividedPowers.IntegerRescaleEntry

/-! # A rescaled integer identity determines all the factorial-weighted rows -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)
open Coefficients Cleared

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_rescale_rows (b : ℕ) (p k F R S d z C H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (eq : let q := pw p k
      let c : TableContext Γ := ⟨q,F,R,S,succ d,hq,hF,hR⟩
      rescaleHom c z (ofTable c (sequence readT (succ d) H)) =
        ofTable c (integerColumn b readT q F R S d C)) :
    let T := sequence readT (succ d) (derivativeRows p k F d H)
    Γ ⊢[PRAAx] weightedRows p k F R S (jetRescale (pw p k) F R S (succ d) z T)
      (integerTheta b C d) d := by
  let q := pw p k
  let c : TableContext Γ := ⟨q,F,R,S,succ d,hq,hF,hR⟩
  have codes := (of_table_eq c).mp eq
  change Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S)
      (jetRescale q F R S (succ d) z (sequence readT (succ d) H)) ≐
    jetAct q F R S (succ d) (coeffUnit q F R S) (integerColumn b readT q F R S d C) at codes
  refine weighted_after_rescale _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF ?_
  unfold q at codes
  ipra_enter [hi] with [hp,hq,hF,hR,codes] using [pw,subst_prime,subst_integerTheta,
    subst_jetAct,subst_coeffUnit,subst_jetRescale,subst_sequence,subst_integerColumn]
  ipra_scope i sh Δ shifting [p,k,F,R,S,d,z,C,H]
  let v : TableContext Δ := ⟨pw p' k',F',R',S',d',hq,hF,hR⟩
  refine (integer_rescale_entry v b z' C' H' i hi ?_).eqTrans
    (signed_pair_image _ _ _ _ _ _ hp).eqSymm
  exact (of_table_eq (atLength v (succ d'))).mpr codes

#print axioms integer_rescale_rows

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
