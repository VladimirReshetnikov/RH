import IPRADerivations.Algebra.FiniteSeries.WordMonomialSum
import IPRADerivations.Algebra.FiniteSeries.RightProduct

/-! # Expanding a product with a packed word table over raw addresses -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordTermData (d U q F R S W Y : PTm n) :=
  pairT (pairT (pairT d U) (pairT q F)) (pairT (pairT R S) (pairT W Y))
omit [Coefficients] in
ipra_subst wordTermData

/-- Multiply the monomial at the packed index for z by Y. -/
def wordTermBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let v := sndT (sndT (var 1))
  let d := fstT a
  let U := sndT a
  let q := fstT b
  let F := sndT b
  let N := wordLength d U
  let z := var 0
  jetMul q F (fstT c) (sndT c) N
    (jetMonomial q F N (wordIndex d U z (wordDegree d U z)) (entry (fstT v) z)) (sndT v)

theorem word_term_at (d U q F R S W Y z : PTm n) :
    Γ ⊢[PRAAx] inst2 wordTermBody z (wordTermData d U q F R S W Y) ≐
      jetMul q F R S (wordLength d U)
        (jetMonomial q F (wordLength d U) (wordIndex d U z (wordDegree d U z)) (entry W z)) Y := by
  ipra_eval [wordTermBody,wordTermData,subst_jetMul,subst_jetMonomial,subst_wordLength,
    subst_wordIndex,subst_wordDegree,subst_entry]

/-- Sum over the plain addresses of W. The multiplication itself reduces
the coefficients, so the entries of W need no normalization hypothesis. -/
theorem word_table_mul_sum (d U q F R S W Y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S (wordLength d U) (wordTable d U q F W) Y ≐
      jetSum wordTermBody q F (wordLength d U) (wordBlock d U) (wordTermData d U q F R S W Y) := by
  refine (jet_mul_reduce_left _ _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (word_table_monomial_sum _ _ _ _ _ hq) (.eqRefl _)).eqTrans ?_
  refine jet_sum_mul_right _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hz] using [subst_wordLength,subst_wordTableData,subst_wordTermData]
  exact (jet_mul_congr _ _ _ _ _ (word_monomial_at _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (word_term_at _ _ _ _ _ _ _ _ _).eqSymm

#print axioms word_term_at
#print axioms word_table_mul_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
