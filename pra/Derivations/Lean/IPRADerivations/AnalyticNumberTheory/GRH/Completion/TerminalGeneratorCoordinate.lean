import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorTranslate

/-! Compare actual polynomial coordinates with finite labelled
projections of the supplied packet images. Retain the support
sum only in selected columns, as in the source construction. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorCoordinate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteSum renaming sum → gsum
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open TerminalCrossPolynomial (value)
open TerminalCrossStack (at_row)
open TerminalGeneratorProjection (source query controls read target error approx multiply transport accumulate)
open TerminalGeneratorReadback (charge)
open TerminalGeneratorTranslate (entries)
open TerminalThetaPolynomial (group inputs weights coordinate degree at_coordinate)
open TerminalTracePacket (packet at_group)
open TerminalTraceFamily (auxiliary direct_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (U m i j X : PTm n) := pairT U (pairT (pairT m i) (pairT j X))

def term (U m i j X t : PTm n) :=
  qmul (TerminalGeneratorTranslate.sum U m i t j X) (target (cell (group U) t zero) m i)

def directTerm (U m i j t : PTm n) :=
  qmul (target (cell (fstT U) t j) m i) (target (cell (sndT U) t zero) m i)

def body : PTm 2 :=
  let a := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  term (fstT (var 1)) (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def directBody : PTm 2 :=
  let a := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  directTerm (fstT (var 1)) (fstT a) (sndT a) (fstT b) (var 0)

def projected (U m i j G X : PTm n) := gsum body G (data U m i j X)
def direct (U m i j G : PTm n) := gsum directBody G (data U m i j zero)

def selectedRows (A U m D B j G X : PTm n) := Fm.all (lt (var 0) (Syn.shift G) ⟶
  entries (Syn.shift A) (Syn.shift U) (Syn.shift m) (Syn.shift D) (Syn.shift B)
    (var 0) (Syn.shift j) (Syn.shift X) ⋏
  source (Syn.shift A) (Syn.shift m) (Syn.shift D) (Syn.shift B)
    (cell (group (Syn.shift U)) (var 0) zero))

def directRows (A U m D B j G : PTm n) := Fm.all (lt (var 0) (Syn.shift G) ⟶
  source (Syn.shift A) (Syn.shift m) (Syn.shift D) (Syn.shift B)
    (cell (fstT (Syn.shift U)) (var 0) (Syn.shift j)) ⋏
  source (Syn.shift A) (Syn.shift m) (Syn.shift D) (Syn.shift B)
    (cell (sndT (Syn.shift U)) (var 0) zero))

def rate (E B G X : PTm n) := G*error (X*error E E B B) E (X*(B*B)) B
def directRate (E B G : PTm n) := G*error E E B B

ipra_subst data
ipra_subst term
ipra_subst directTerm
ipra_subst projected
ipra_subst direct
ipra_subst selectedRows [Syn.subst_shift,Syn.shift_subst]
ipra_subst directRows [Syn.subst_shift,Syn.shift_subst]
ipra_subst rate
ipra_subst directRate

theorem term_at (U m i j X t : PTm n) :
    Γ ⊢[PRAAx] inst2 body t (data U m i j X) ≐ term U m i j X t := by
  ipra_eval [body,data]

theorem direct_term_at (U m i j t : PTm n) :
    Γ ⊢[PRAAx] inst2 directBody t (data U m i j zero) ≐ directTerm U m i j t := by
  ipra_eval [directBody,data]

theorem selected (A U m H Q D i z R B N G X j : PTm n)
    (h : Γ ⊢[PRAAx] query A m H Q D i z R)
    (hj : Γ ⊢[PRAAx] lt j N) (s : Γ ⊢[PRAAx] selectedRows A U m D B j G X) :
    Γ ⊢[PRAAx] approx
      (value (coordinate (packet A m U N G X) (pred m) N G X j) (degree (pred m)) z)
      (projected U m i j G X) (rate (charge m H Q B) B G X) (G*((X*(B*B))*B)) R := by
  have a := (at_coordinate (packet A m U N G X) (pred m) N G X z j hj).eqTrans
    (right_map_cell _ _ N G one j zero hj (le_refl one))
  refine transport a (.eqRefl _) ?_
  unfold scalarDot projected rate
  refine accumulate _ _ _ _ _ _ _ _ (controls h).andE₂ ?_
  ipra_enter [ht] with [h,s,hj]
  ipra_scope t sh Δ shifting [A,U,m,N,G,X,z,i,j]
  ipra_specialize s at t as b with [ht] using [selectedRows]
  have k := controls h
  have u := TerminalGeneratorTranslate.selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ht hj b.andE₁
  have w := (at_row false (group (packet A' m' U' N' G' X')) (pred m'+pred m') G' one z' t zero ht
    (le_refl one)).eqTrans (at_group _ _ _ _ _ _ _ _ k.andE₁ ht)
  exact transport (scalar_body_at _ _ _ _ _) (term_at U' m' i' j' X' t)
    (multiply k.andE₂ u (read h b.andE₂ w))

theorem extra (A U m H Q D i z R B N G X j : PTm n)
    (h : Γ ⊢[PRAAx] query A m H Q D i z R)
    (hX : Γ ⊢[PRAAx] le one X) (hj : Γ ⊢[PRAAx] lt j N)
    (s : Γ ⊢[PRAAx] directRows A U m D B j G) :
    Γ ⊢[PRAAx] approx
      (value (coordinate (auxiliary A m U N G X) (pred m) N G X j) (degree (pred m)) z)
      (direct U m i j G) (directRate (charge m H Q B) B G) (G*(B*B)) R := by
  have a := (at_coordinate (auxiliary A m U N G X) (pred m) N G X z j hj).eqTrans
    (right_map_cell _ _ N G one j zero hj (le_refl one))
  refine transport a (.eqRefl _) ?_
  unfold scalarDot direct directRate
  refine accumulate _ _ _ _ _ _ _ _ (controls h).andE₂ ?_
  ipra_enter [ht] with [h,s,hX,hj]
  ipra_scope t sh Δ shifting [A,U,m,N,G,X,z,i,j]
  ipra_specialize s at t as b with [ht] using [directRows]
  have k := controls h
  have u := TerminalGeneratorTranslate.extra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hX ht hj b.andE₁
  have w := (at_row false (group (auxiliary A' m' U' N' G' X')) (pred m'+pred m') G' one z' t zero ht
    (le_refl one)).eqTrans (direct_weight _ _ _ _ _ _ _ _ k.andE₁ ht)
  exact transport (scalar_body_at _ _ _ _ _) (direct_term_at U' m' i' j' t)
    (multiply k.andE₂ u (read h b.andE₂ w))

#print axioms selected
#print axioms extra

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorCoordinate
