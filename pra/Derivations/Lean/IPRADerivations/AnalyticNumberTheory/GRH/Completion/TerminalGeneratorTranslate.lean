import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorProjection

/-! At one embedding label, compare the whole translated response
with the original weighted sum over its support. The auxiliary packet
instead has a direct matrix of translated values. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorTranslate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteSum renaming sum → gsum
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open TerminalCrossStack (at_row at_adjoint)
open TerminalGeneratorProjection (source query controls read target error approx multiply transport accumulate)
open TerminalGeneratorReadback (charge)
open TerminalThetaPolynomial (response support group inputs at_input at_chain at_translate)
open TerminalTracePacket (packet at_response at_support)
open TerminalTraceFamily (auxiliary direct_input)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pair (U m i t j x : PTm n) :=
  qmul (target (cell (response U t) x j) m i) (target (cell (support U) x zero) m i)

def data (U m i t j : PTm n) := pairT U (pairT (pairT m i) (pairT t j))

def body : PTm 2 :=
  let a := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  pair (fstT (var 1)) (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def sum (U m i t j X : PTm n) := gsum body X (data U m i t j)

def entries (A U m D B t j X : PTm n) := Fm.all (lt (var 0) (Syn.shift X) ⟶
  source (Syn.shift A) (Syn.shift m) (Syn.shift D) (Syn.shift B)
    (cell (response (Syn.shift U) (Syn.shift t)) (var 0) (Syn.shift j)) ⋏
  source (Syn.shift A) (Syn.shift m) (Syn.shift D) (Syn.shift B)
    (cell (support (Syn.shift U)) (var 0) zero))

ipra_subst pair
ipra_subst data
ipra_subst sum
ipra_subst entries [Syn.subst_shift,Syn.shift_subst]

theorem at_body (U m i t j x : PTm n) :
    Γ ⊢[PRAAx] inst2 body x (data U m i t j) ≐ pair U m i t j x := by
  ipra_eval [body,data]

theorem selected (A U m H Q D i z R B N G X t j : PTm n)
    (h : Γ ⊢[PRAAx] query A m H Q D i z R)
    (ht : Γ ⊢[PRAAx] lt t G) (hj : Γ ⊢[PRAAx] lt j N)
    (s : Γ ⊢[PRAAx] entries A U m D B t j X) :
    Γ ⊢[PRAAx] approx (cell (inputs (packet A m U N G X) (pred m) N G X z) j t)
      (sum U m i t j X) (X*error (charge m H Q B) (charge m H Q B) B B) (X*(B*B)) R := by
  let P := packet A m U N G X
  have a := (at_input P (pred m) N G X z j t hj ht).eqTrans
    ((TerminalCrossPolynomial.congr (at_chain P (pred m) N G X t j ht hj)).eqTrans
      ((at_translate _ _ _ _ _ _ _ hj).eqTrans (right_map_cell _ _ N X one j zero hj (le_refl one))))
  refine transport a (.eqRefl _) ?_
  unfold scalarDot sum
  refine accumulate _ _ _ _ _ _ _ _ (controls h).andE₂ ?_
  ipra_enter [hx] with [h,s,ht,hj] using [P]
  ipra_scope x sh Δ shifting [A,U,m,N,G,X,z,t,j]
  ipra_specialize s at x as b with [hx] using [entries]
  have k := controls h
  have u := (at_adjoint (response (packet A' m' U' N' G' X') t') (pred m') X' N' z' j' x hj hx).eqTrans
    (at_response _ _ _ _ _ _ _ _ _ _ k.andE₁ ht hx hj)
  have v := (at_row false (support (packet A' m' U' N' G' X')) (pred m') X' one z' x zero hx
    (le_refl one)).eqTrans (at_support _ _ _ _ _ _ _ _ k.andE₁ hx)
  exact transport (scalar_body_at _ _ _ _ _) (at_body _ _ _ _ _ _)
    (multiply k.andE₂ (read h b.andE₁ u) (read h b.andE₂ v))

theorem extra (A U m H Q D i z R B N G X t j : PTm n)
    (h : Γ ⊢[PRAAx] query A m H Q D i z R)
    (hX : Γ ⊢[PRAAx] le one X) (ht : Γ ⊢[PRAAx] lt t G) (hj : Γ ⊢[PRAAx] lt j N)
    (s : Γ ⊢[PRAAx] source A m D B (cell (fstT U) t j)) :
    Γ ⊢[PRAAx] approx (cell (inputs (auxiliary A m U N G X) (pred m) N G X z) j t)
      (target (cell (fstT U) t j) m i) (charge m H Q B) B R :=
  read h s (direct_input _ _ _ _ _ _ _ _ _ (controls h).andE₁ hX ht hj)

#print axioms selected
#print axioms extra

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorTranslate
