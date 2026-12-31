import IPRADerivations.Algebra.QuadraticRectangleBound
import IPRADerivations.Algebra.QuadraticRectanglePair
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTargetCount
import IPRADerivations.Foundations.BoundedRowReversal

/-! # Count two short integral matrices and one residue action

Equal short labels recover both matrices over the integers.
The local matrix only needs to agree modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.QBody
  (rectSmall subst_rectSmall agrees rect_equal_of_mod rect_mod_of_agrees packPair subst_packPair
    pack_pair_iff pack_pair_bound)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows onPairs onRows_pair holdSecond)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank boundedVia)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shortPair (G R : QBody) (P U b x i : PTm n) :=
  rectSmall G b (U*U) (phi P) (pairT i x) ⋏ rectSmall R b (U*U) (phi P) (pairT i x)

ipra_subst shortPair [subst_rectSmall,phi,subst_pairT]

def shortPairs (G R : QBody) (mask : PTm 2) (N P U b x : PTm n) :=
  onRows mask N x (shortPair G R (Syn.shift P) (Syn.shift U) (Syn.shift b) (Syn.shift x) (var 0))

def separatesPair (G R A : QBody) (F : PTm 2) (P U K x i j : PTm n) :=
  agrees G G (U*U) (phi P) (pairT i x) (pairT j x) ⟶
  agrees R R (U*U) (phi P) (pairT i x) (pairT j x) ⟶
  equalActions A F P U K x i j ⟶ i ≐ j

def refinement (G R A : QBody) (F mask : PTm 2) (N P U K x : PTm n) :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  onPairs mask N x (separatesPair G R A F (up P) (up U) (up K) (up x) (var 1) (var 0))

def shortArgs (x P U b : PTm n) := pairT x (pairT P (pairT U b))

ipra_subst shortArgs [subst_pairT]

private def shortTerm (G R : QBody) : PTm 5 :=
  packPair G R (succ (var 4+var 4)) (var 3*var 3) (phi (var 2)) (pairT (var 0) (var 1))

def shortTag (G R : QBody) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 3 (var 1))) (shortTerm G R)

private theorem short_tag_at (G R : QBody) (x P U b i : PTm n) :
    Γ ⊢[PRAAx] inst2 (shortTag G R) i (shortArgs x P U b) ≐
      packPair G R (succ (b+b)) (U*U) (phi P) (pairT i x) := by
  refine (subst_pairVector_eq (k := 3) (shortTerm G R) i ![x,P,U,b]).eqTrans ?_
  simp only [shortTerm,subst_packPair,phi,subst_pairT,subst_ap2,PTm.subst_succ,PTm.subst_mul,PTm.subst_add]
  exact .eqRefl _

theorem short_tag_iff (G R : QBody) (P U x b i j : PTm n)
    (l : Γ ⊢[PRAAx] shortPair G R P U b x i) (r : Γ ⊢[PRAAx] shortPair G R P U b x j) :
    Γ ⊢[PRAAx] Fm.iff
      (inst2 (shortTag G R) i (shortArgs x P U b) ≐ inst2 (shortTag G R) j (shortArgs x P U b))
      (agrees G G (U*U) (phi P) (pairT i x) (pairT j x) ⋏
        agrees R R (U*U) (phi P) (pairT i x) (pairT j x)) := by
  have u := short_tag_at (Γ := Γ) G R x P U b i
  have v := short_tag_at (Γ := Γ) G R x P U b j
  have k := Common.one_le_succ (Γ := Γ) (b+b)
  have t := pack_pair_iff G R G R _ (U*U) (phi P) (pairT i x) (pairT j x) k
  refine .iffI ?_ ?_
  · ipra_enter [e] with [u,v,t,l,r]
    have m := t.iffMp (u.eqSymm.eqTrans (e.eqTrans v))
    exact .andI (rect_equal_of_mod G G _ _ _ _ _ l.andE₁ r.andE₁ m.andE₁)
      (rect_equal_of_mod R R _ _ _ _ _ l.andE₂ r.andE₂ m.andE₂)
  · ipra_enter [m] with [k,u,v,t]
    have e := t.iffMpr (.andI (rect_mod_of_agrees _ _ _ _ _ _ _ k m.andE₁)
      (rect_mod_of_agrees _ _ _ _ _ _ _ k m.andE₂))
    exact u.eqTrans (e.eqTrans v.eqSymm)

private theorem short_separated (G R A : QBody) (F mask : PTm 2) (N P U K b x : PTm n)
    (h : Γ ⊢[PRAAx] shortPairs G R mask N P U b x)
    (s : Γ ⊢[PRAAx] refinement G R A F mask N P U K x) :
    Γ ⊢[PRAAx] separated A F mask (shortTag G R) N P U K x (shortArgs x P U b) := by
  unfold shortPairs at h
  have rows := step_of_all (step_of_all (onRows_pair h))
  have left := rows.andE₁
  have right := rows.andE₂
  simp only [Fm.shift,subst_shortPair] at left
  simp only [subst_shortPair,holdSecond,
    LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift'] at right
  refine .allI (.impI (.impI (.allI (.impI (.impI ?_)))))
  simp only [Syn.shift,subst_shortArgs]
  have e := short_tag_iff G R _ _ _ _ _ _ left right
  have u := step_of_all (step_of_all s)
  exact .impI ((u.wk.impE (e.wk.iffMp .hyp0).andE₁).impE (e.wk.iffMp .hyp0).andE₂)

theorem short_tag_bounded (G R : QBody) (mask : PTm 2) (N P U b x : PTm n) :
    Γ ⊢[PRAAx] boundedVia mask (shortTag G R) N
      (pw (succ (b+b)) (num 4*phi P*(U*U))) x (shortArgs x P U b) := by
  unfold boundedVia
  ipra_enter [_hi,_a] using [subst_shortArgs,phi,pw]
  exact lt_congr (short_tag_at G R _ _ _ _ _).eqSymm (.eqRefl _)
    (pack_pair_bound G R _ _ _ _ (Common.one_le_succ _))

theorem refined_count (G R A : QBody) (F mask : PTm 2) (N P U K b x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] shortPairs G R mask N P U b x)
    (s : Γ ⊢[PRAAx] refinement G R A F mask N P U K x) :
    Γ ⊢[PRAAx] le (rank mask N x)
      (pw (succ (b+b)) (num 4*phi P*(U*U))*pw K (two*phi P*(U*U))) := by
  exact target_count A F mask (shortTag G R) N _ P U K x _ hp hk
    (short_tag_bounded G R mask N P U b x) (short_separated G R A F mask N P U K b x h s)

#print axioms short_tag_iff
#print axioms short_tag_bounded
#print axioms short_separated
#print axioms refined_count

end LeanProofs.IPRA.Analysis.CyclotomicFrame
