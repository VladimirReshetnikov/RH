import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectionColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedTable

/-! The real part of the triple product Y(k,j) conj(Y(i,j)) P(i,k)
is precisely the sum of the two signed channels in the corresponding
column of the projector window. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (represents qmul_represents scalar_congr)
open GaussianRationalConjugation (point_represents)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
open GaussianRootAlgebra (re_mul im_mul)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open FiniteGramEnergy (entry)
open SpreadGramEntries (Coordinates channel channel_at dotCell product atIndex)
open SpreadGramExchange (col col_entry col_sum val_add)
open SpreadProjectorGram (Projector parameter subst_parameter weighted weighted_at columns inputs)
open SpreadProjectorTrace (entryAt subst_entryAt)
open SpreadTranslatedTable (at_cell)
open SpreadProjectionPairing (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def work (P : Projector) (X : Coordinates) :=
  col (weighted P.re (channel X false false)) + col (weighted P.im (channel X false true))

theorem work_sum (P : Projector) (X : Coordinates) (L N j x : PTm n) :
    ZT.toZ Γ ((work P X).sum (L*L) (pairT j (parameter L N x))) =
      ZT.toZ Γ ((columns P X).val j (inputs L N x)) := by
  unfold work columns inputs
  rw [ZB.toZ_sum_add,val_add,col_sum,col_sum]

private theorem factor (a : ZB) (X : Coordinates) (imag : Bool) (L N j x u : PTm n) :
    let y := parameter L N x
    ZT.toZ Γ ((col (weighted a (channel X false imag))).val u (pairT j y)) =
      ZT.toZ Γ (a.val u y) * ZT.toZ Γ (dotCell X false imag (rem u L) (quo u L) j x) := by
  intro y
  rw [col_entry,weighted_at,ZT.toZ_mul]
  refine congrArg (ZT.toZ Γ (a.val u y) * ·) (Eq.trans ?_ (channel_at X false imag u j L x))
  let f := channel X false imag
  exact congrArg₂ (· - ·)
    (natEq (congrInst3 f.pos (.eqRefl u) (.eqRefl j) (snd_pair N (pairT L x))))
    (natEq (congrInst3 f.neg (.eqRefl u) (.eqRefl j) (snd_pair N (pairT L x))))

theorem numerator (P : Projector) (X : Coordinates) (E Y L N g d x D R j u : PTm n)
    (hP : Γ ⊢[PRAAx] SpreadProjectorSize.clears P E L N x D)
    (hX : Γ ⊢[PRAAx] SpreadTranslatedTable.clears X Y L d g x R)
    (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] le one R)
    (hj : Γ ⊢[PRAAx] lt j d) (hu : Γ ⊢[PRAAx] lt u (L*L)) :
    Γ ⊢[PRAAx] reads (inst2 body u (data E Y L j))
      ((work P X).val u (pairT (g*d+j) (parameter L N x))) (R*(R*D)) := by
  have pos := Common.pos_of_one_le hL
  have hi := (div_mod_at (x := u) pos).andE₂
  have hk := Division.quo_lt_of_lt_mul pos hu
  let y := parameter L N x
  have coeff : Γ ⊢[PRAAx] represents (entryAt E L u) (code (P.re.val u y) (P.im.val u y)) D := by
    ipra_elim hP at u with [hu] using [SpreadProjectorSize.clears,y,subst_entryAt,subst_parameter,
      GaussianRationalHorner.subst_represents,ComplexLogarithmRemainder.subst_code,ZB.val,ZT.subst]
  have l := point_represents _ _ _ hR (at_cell X _ _ _ _ _ _ _ _ hX hi hj)
  have r := at_cell X _ _ _ _ _ _ _ _ hX hk hj
  have e := qmul_represents _ _ _ _ _ _ hR (Common.one_le_mul _ _ hR hD) r
    (qmul_represents _ _ _ _ _ _ hR hD l coeff)
  refine scalar_congr (congrFst (body_at _ _ _ _ _).eqSymm) ?_ (.eqRefl _) e.andE₁
  apply ZT.derive
  simp only [work,val_add,factor,re_mul,im_mul,re_conjugate,im_conjugate,eval_re_code,
    eval_im_code,dotCell,product,atIndex,Bool.false_eq_true,if_false,if_true,
    ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,y]
  ring

#print axioms numerator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace
