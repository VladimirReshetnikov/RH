import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivative
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale

/-! # Multiply the original derivative by the variable, coefficient by coefficient -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianRationalEulerDerivative

open_ipra
open GaussianRationalHorner (horner evaluate hornerF horner_zero horner_succ qzero qadd qmul qmul_canonical)
open GaussianRationalHornerDerivative (derivativePrefix prefixF prefix_zero prefix_succ)
open GaussianRationalNaturalScale
  (natScale subst_natScale natScale_as_product natScale_congr natScale_zero natScale_one_canonical natScale_add natScale_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_add qzero_canonical qmul_zero_right)
open GaussianReciprocalHorner (qadd_zero_right qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSumAlgebra (qadd_associative shuffle_four)
open GaussianRationalCoefficientScaling (qmul_add)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body : PTm 2 := natScale (monus (sndT (var 1)) (var 0)) (entry (fstT (var 1)) (var 0))
def eulerCoefficients (C m : PTm n) : PTm n := sequence body (succ m) (pairT C m)
ipra_subst eulerCoefficients

theorem euler_length (C m : PTm n) : Γ ⊢[PRAAx] length (eulerCoefficients C m) ≐ succ m := sequence_length _ _ _

theorem euler_coefficient (C m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] entry (eulerCoefficients C m) i ≐ natScale (monus m i) (entry C i) := by
  refine (sequence_decode body hi).eqTrans ?_
  simp only [body, inst2, subst_natScale, PTm.subst_monus, subst_fstT, subst_sndT, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact natScale_congr (congrMonus (snd_pair _ _) (.eqRefl _))
    (Foundations.SequenceComposition.entry_congr (fst_pair _ _) (.eqRefl _))

private theorem distribute_scale (r a b : PTm n) : Γ ⊢[PRAAx]
    qadd (natScale r a) (natScale r b) ≐ natScale r (qadd a b) :=
  (qadd_congr (natScale_as_product r a) (natScale_as_product r b)).eqTrans
    ((qmul_add _ _ _).eqSymm.eqTrans (natScale_as_product r _).eqSymm)

private theorem euler_step_algebra (d v c z r : PTm n) : Γ ⊢[PRAAx]
    qadd (qmul (qadd (qmul z d) (natScale (succ r) v)) z) (natScale r c) ≐
      qadd (qmul z (qadd (qmul d z) v)) (natScale r (qadd (qmul v z) c)) := by
  have scale : Γ ⊢[PRAAx] qmul (natScale (succ r) v) z ≐ qadd (natScale r (qmul v z)) (qmul v z) :=
    (qmul_commutative _ _).eqTrans ((natScale_product _ _ _).eqTrans
      ((natScale_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
        ((natScale_congr (succ_eq_add_one r) (.eqRefl _)).eqTrans
          ((natScale_add r one (qmul v z)).eqTrans
            (qadd_congr (.eqRefl _) (natScale_one_canonical _ (qmul_canonical _ _)))))))
  have first : Γ ⊢[PRAAx] qadd (qmul z (qmul d z)) (qmul v z) ≐ qmul z (qadd (qmul d z) v) :=
    (qadd_congr (.eqRefl _) (qmul_commutative v z)).eqTrans (qmul_add z (qmul d z) v).eqSymm
  exact (qadd_congr ((GaussianRationalPolynomialBuffers.distribute_right _ _ _).eqTrans
      (qadd_congr (qmul_associative z d z) scale)) (.eqRefl _)).eqTrans
    ((qadd_congr (qadd_associative _ _ _).eqSymm (.eqRefl _)).eqTrans
      ((shuffle_four _ _ _ _).eqTrans (qadd_congr first (distribute_scale r _ _))))

private def eulerLaw (C m z k : PTm n) : Fm PTm n := le k (succ m) ⟶
  horner (eulerCoefficients C m) z k ≐
    qadd (qmul z (derivativePrefix C z k)) (natScale (monus (succ m) k) (horner C z k))
ipra_subst eulerLaw

private theorem euler_step (C m z k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ m))
    (ih : Γ ⊢[PRAAx] eulerLaw C m z k) : Γ ⊢[PRAAx]
    horner (eulerCoefficients C m) z (succ k) ≐ qadd (qmul z (derivativePrefix C z (succ k)))
      (natScale (monus (succ m) (succ k)) (horner C z (succ k))) := by
  have e : Γ ⊢[PRAAx] monus (succ m) k ≐ succ (monus m k) :=
    (Common.monus_succ_of_lt hk).eqTrans (congrSucc (succ_monus_succ m k))
  have prev := (ih.impE (le_of_lt hk)).eqTrans
    (qadd_congr (.eqRefl _) (natScale_congr e (.eqRefl _)))
  exact (horner_succ _ _ _).eqTrans
    ((qadd_congr (qmul_congr prev (.eqRefl _)) (euler_coefficient C m k hk)).eqTrans
      ((euler_step_algebra _ _ _ _ _).eqTrans (qadd_congr
        (qmul_congr (.eqRefl _) (prefix_succ C z k).eqSymm)
        (natScale_congr (succ_monus_succ m k).eqSymm (horner_succ C z k).eqSymm))))

/-- The constructed finite buffer evaluates to the original derivative times
the same evaluation point, including constant source buffers. -/
theorem euler_evaluation (C m z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ m) :
    Γ ⊢[PRAAx] evaluate (eulerCoefficients C m) z ≐ qmul z (GaussianRationalHornerDerivative.evaluate C z) := by
  let sh := fun t : PTm n => Syn.shift t
  have all : Γ ⊢[PRAAx] .all (eulerLaw (sh C) (sh m) (sh z) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [sh, subst_eulerLaw]
    · exact .impI ((horner_zero (eulerCoefficients C m) z).eqTrans
        ((qadd_congr ((qmul_congr (.eqRefl _) (prefix_zero C z)).eqTrans (qmul_zero_right z))
          ((natScale_congr (.eqRefl _) (horner_zero C z)).eqTrans
            ((natScale_as_product _ _).eqTrans (qmul_zero_right _)))).eqTrans
          (qzero_add _ qzero_canonical)).eqSymm).wk
    · exact .impI (euler_step _ _ _ _ Prf.hyp0 Prf.hyp1)
  have atEnd : Γ ⊢[PRAAx] eulerLaw C m z (succ m) := by ipra_simpa_inst [sh, subst_eulerLaw] using all.allE (succ m)
  exact (congrAp3 hornerF (euler_length C m) (.eqRefl _) (.eqRefl _)).eqTrans
    ((atEnd.impE (le_refl _)).eqTrans ((qadd_congr
      (qmul_congr (.eqRefl _) (congrAp3 prefixF hC.eqSymm (.eqRefl _) (.eqRefl _)))
      ((natScale_congr (monus_self _) (.eqRefl _)).eqTrans (natScale_zero _))).eqTrans
      (qadd_zero_right _ (qmul_canonical _ _))))

end LeanProofs.IPRA.Analysis.GaussianRationalEulerDerivative
