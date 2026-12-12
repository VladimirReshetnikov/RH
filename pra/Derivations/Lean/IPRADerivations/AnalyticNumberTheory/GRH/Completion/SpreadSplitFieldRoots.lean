import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelRootLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.ConjugateProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Horner

/-! The product over the conjugates of g^a separates a least
exponent from every smaller exponent. Only values through a
are needed to read the first root of a coefficient word. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)
open Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Primitive

variable {p d H g w a b : PTm n}

theorem avoids_earlier (h : Γ ⊢[PRAAx] WordField.valid p d H)
    (hg : Γ ⊢[PRAAx] WordField.generator p d H g)
    (ha : Γ ⊢[PRAAx] lt a (WordField.size p d))
    (f : Γ ⊢[PRAAx] leader p (WordField.size p d) d a ≐ a)
    (hb : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] WordField.avoids p d H (WordField.power p d H g a) (WordField.power p d H g b) d := by
  unfold WordField.avoids
  ipra_enter [hj,e] with [h,hg,ha,f,hb] using
    [WordField.subst_power,WordField.subst_valid,WordField.subst_generator,
      WordField.subst_size,WordField.subst_conjugate,subst_leader]
  have r := WordField.read_exponent h hg _ _ (lt_of_lt_of_le hb (le_of_lt ha)) e
  have o := in_orbit _ _ _ _ _ _ hj r
  exact le_lt_absurd _ (le_congr f (.eqRefl _) (least _ _ _ _ _ o)) hb

def factors (p d H g w a : PTm n) :=
  Fm.all (le (var 0) (Syn.shift a) ⟶
    WordField.atPower (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift g) (Syn.shift w) (var 0) ≐
    WordField.product (Syn.shift p) (Syn.shift d) (Syn.shift H)
      (WordField.power (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift g) (Syn.shift a))
      (WordField.power (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift g) (var 0)) (Syn.shift d))

ipra_subst factors [Syn.subst_shift,Syn.shift_subst,WordField.subst_atPower,
  WordField.subst_product,WordField.subst_power]

theorem factor_at (ok : Γ ⊢[PRAAx] factors p d H g w a) (hb : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] value WordField.evaluation b w (WordField.args p d H g) ≐
      WordField.product p d H (WordField.power p d H g a) (WordField.power p d H g b) d := by
  refine (WordField.evaluate _ _ _ _ _ _).eqTrans ?_
  ipra_elim ok at b with [hb] using [factors,WordField.subst_atPower,
    WordField.subst_product,WordField.subst_power]

#print axioms avoids_earlier
#print axioms factor_at

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
