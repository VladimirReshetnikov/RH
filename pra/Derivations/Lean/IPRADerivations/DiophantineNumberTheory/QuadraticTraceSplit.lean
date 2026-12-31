import ConciseIPRA.Interpretation
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceDualTests

/-! # Two local tests for the quadratic trace lattice

Modulo any positive divisor P of T^k the two evaluations of f+βg
are f+rg and f+(1−r)g, where r is the k-th lifted root. The first
belongs to the dual for R and the second vanishes. Their difference
recovers g because 2r is nilpotent. No symmetry of R is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root subst_root)
open QuadraticGenerator (project subst_project killed_of_project project_of_killed)
open SignedEuclidean (remainder subst_remainder quotient subst_quotient
  zero_of_multiple multiple_of_zero nilpotent_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The value at β = r, with parameter (r,y). -/
def rootColumn (f g : ZB) : ZB :=
  ZB.bundle (k := 1) (ZT.ofNat one * f.val (var 0) (var 2) +
    ZT.ofNat (var 1) * g.val (var 0) (var 2))

theorem rootColumn_at (f g : ZB) (r y i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((rootColumn f g).val i (pairT r y))
      (ZT.ofNat one * f.val i y + ZT.ofNat r * g.val i y) := by
  have e := ZB.bundle_at (Γ := Γ) (k := 1) (ZT.ofNat one * f.val (var 0) (var 2) +
    ZT.ofNat (var 1) * g.val (var 0) (var 2)) i ![r,y]
  simp only [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val,one,
    PTm.subst_succ,PTm.subst_zero] at e
  exact e

/-- At β = 1−r the value must be zero modulo P in every coordinate. -/
def complementZero (f g : ZB) (N P r y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    remainder (project (Syn.shift r) (f.val (var 0) (Syn.shift y))
      (g.val (var 0) (Syn.shift y))) (Syn.shift P) ≐ zero)

def splitSupport (R f g : ZB) (N P r y : PTm n) :=
  inDual R (rootColumn f g) N P (pairT r y) ⋏ complementZero f g N P r y

ipra_subst complementZero [subst_remainder,subst_project,ZB.subst_val]
ipra_subst splitSupport [subst_inDual,subst_complementZero]

private def complementQuotient (f g : ZB) : ZB :=
  ZB.bundle (k := 2) (quotient
    (project (var 2) (f.val (var 0) (var 3)) (g.val (var 0) (var 3))) (var 1))

private theorem quotient_at (f g : ZB) (P r y i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((complementQuotient f g).val i (pairT P (pairT r y)))
      (quotient (project r (f.val i y) (g.val i y)) P) := by
  have e := ZB.bundle_at (Γ := Γ) (k := 2) (quotient
    (project (var 2) (f.val (var 0) (var 3)) (g.val (var 0) (var 3))) (var 1)) i ![P,r,y]
  simp only [subst_quotient,subst_project,ZB.subst_val] at e
  exact e

private theorem project_quotient {a b q : ZT n} {P r : PTm n}
    (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] remainder (project r a b) P ≐ zero)
    (e : Γ ⊢[PRAAx] ZT.eq q (quotient (project r a b) P)) :
    Γ ⊢[PRAAx] ZT.eq a ((ZT.ofNat r - ZT.ofNat one) * b + ZT.ofNat P * q) := by
  ipra_zlc [project] multiple_of_zero hp h - 𝔞 P * e

private theorem complement_split (f g : ZB) (N P r y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] complementZero f g N P r y) :
    Γ ⊢[PRAAx] ZB.combination f g (complementQuotient f g) N y y (pairT P (pairT r y))
      (ZT.ofNat r - ZT.ofNat one) (ZT.ofNat P) := by
  unfold ZB.combination
  ipra_enter [_hi] with [hp] using [subst_pairT,ZT.subst_sub,ZT.subst_ofNat]
  ipra_scope i _ _ shifting [P,r,y]
  exact project_quotient hp h.allImpOpen (quotient_at f g P' r' y' i)

private theorem root_image (R f g : ZB) (N P r y : PTm n) :
    Γ ⊢[PRAAx] ZB.combination (ZB.action R (rootColumn f g)) (ZB.action R f) (ZB.action R g) N
      (ZB.actionArgs N P (pairT r y)) (ZB.actionArgs N P y) (ZB.actionArgs N P y)
      (ZT.ofNat one) (ZT.ofNat r) := by
  refine ZB.action_combination R _ _ _ _ _ _ _ _ _ _ ?_
  unfold ZB.combination
  ipra_enter [_hi] using [subst_pairT,ZT.subst_ofNat]
  exact rootColumn_at f g _ _ _

private theorem forward_probe {P r : PTm n} {A B C : ZT n}
    (hp : Γ ⊢[PRAAx] le one P)
    (hc : Γ ⊢[PRAAx] ZT.eq C (ZT.ofNat one * A + ZT.ofNat r * B))
    (ha : Γ ⊢[PRAAx] remainder A P ≐ zero) (hb : Γ ⊢[PRAAx] remainder B P ≐ zero) :
    Γ ⊢[PRAAx] remainder C P ≐ zero := by
  refine zero_of_multiple (quotient A P + ZT.ofNat r * quotient B P) hp ?_
  ipra_zlc hc + multiple_of_zero hp ha + 𝔞 r * multiple_of_zero hp hb

private theorem backward_probe {P r k : PTm n} {A B C U : ZT n}
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw r k))
    (hc : Γ ⊢[PRAAx] ZT.eq C (ZT.ofNat one * A + ZT.ofNat r * B))
    (hu : Γ ⊢[PRAAx] ZT.eq A ((ZT.ofNat r - ZT.ofNat one) * B + ZT.ofNat P * U))
    (hz : Γ ⊢[PRAAx] remainder C P ≐ zero) :
    Γ ⊢[PRAAx] (remainder A P ≐ zero) ⋏ (remainder B P ≐ zero) := by
  have d := dvd_congr (pw_mul_bases r two k).eqSymm (dvd_mul_all (pw two k) hd)
  have b := nilpotent_cancel P (r*two) k B hp d
    (zero_of_multiple (U - quotient C P) hp (by ipra_zlc hc + hu - multiple_of_zero hp hz))
  refine .andI (zero_of_multiple (quotient C P - ZT.ofNat r * quotient B P) hp ?_) b
  ipra_zlc multiple_of_zero hp hz - hc - 𝔞 r * multiple_of_zero hp b

/-- The matrix parameter M can be independent of the modulus P. -/
private def dualAt (R f : ZB) (N M P y : PTm n) :=
  ZB.allDots (ZB.action R f) N (ZB.actionArgs N M y) P

private theorem root_dualAt (R f g : ZB) (N M P r y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (hf : Γ ⊢[PRAAx] dualAt R f N M P y) (hg : Γ ⊢[PRAAx] dualAt R g N M P y) :
    Γ ⊢[PRAAx] dualAt R (rootColumn f g) N M P (pairT r y) := by
  have c := root_image (Γ := Γ) R f g N M r y
  unfold dualAt ZB.allDots
  ipra_enter [] with [hp,c] using [ZB.subst_combination,ZT.subst_ofNat]
  have e := ZB.combination_dot _ _ _ ZB.probe _ _ _ _ (var 0) _ _ c
  refine forward_probe hp e ?_ ?_
  · simpa only [Syn.shift,ZB.subst_actionArgs] using! hf.allOpen
  · simpa only [Syn.shift,ZB.subst_actionArgs] using! hg.allOpen

private theorem dualAt_of_root (R f g : ZB) (N M P r k y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw r k))
    (h : Γ ⊢[PRAAx] dualAt R (rootColumn f g) N M P (pairT r y) ⋏ complementZero f g N P r y) :
    Γ ⊢[PRAAx] dualAt R f N M P y ⋏ dualAt R g N M P y := by
  have c := root_image (Γ := Γ) R f g N M r y
  have u := ZB.action_combination R f g (complementQuotient f g) N M y y _ _ _
    (complement_split f g N P r y hp h.andE₂)
  let q := ZB.actionArgs N M y
  have both : Γ ⊢[PRAAx] Fm.all
      ((remainder (ZB.dot (ZB.action R f) ZB.probe (Syn.shift N) (Syn.shift q) (var 0))
        (Syn.shift P) ≐ zero) ⋏
       (remainder (ZB.dot (ZB.action R g) ZB.probe (Syn.shift N) (Syn.shift q) (var 0))
        (Syn.shift P) ≐ zero)) := by
    ipra_enter [] with [hp,hd,c,u] using
      [dvd,pw,rem,subst_ap2,ZB.subst_combination,ZT.subst_sub,ZT.subst_ofNat]
    have e := ZB.combination_dot _ _ _ ZB.probe _ _ _ _ (var 0) _ _ c
    have v := ZB.combination_dot _ _ _ ZB.probe _ _ _ _ (var 0) _ _ u
    have z := backward_probe hp hd e v (by
      simpa only [Syn.shift,ZB.subst_actionArgs,subst_pairT] using! h.andE₁.allOpen)
    simpa only [q,Syn.shift,ZB.subst_actionArgs] using! z
  exact .andI (.allI both.allOpen.andE₁) (.allI both.allOpen.andE₂)

theorem root_inDual (R f g : ZB) (N P r y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (hf : Γ ⊢[PRAAx] inDual R f N P y) (hg : Γ ⊢[PRAAx] inDual R g N P y) :
    Γ ⊢[PRAAx] inDual R (rootColumn f g) N P (pairT r y) :=
  root_dualAt R f g N P P r y hp hf hg

theorem dual_of_splitSupport (R f g : ZB) (N P r k y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw r k))
    (h : Γ ⊢[PRAAx] splitSupport R f g N P r y) :
    Γ ⊢[PRAAx] inDual R f N P y ⋏ inDual R g N P y :=
  dualAt_of_root R f g N P P r k y hp hd h

private theorem power_iff_complement (f g : ZB) (N T P k y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k)) :
    Γ ⊢[PRAAx] Fm.iff (powerCondition f g N T P k y) (complementZero f g N P (root T k) y) := by
  refine .iffAll (.iffImp (.iffRefl _) ?_)
  have pos : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift P) := by
    simpa [Fm.shift,Syn.shift] using hp.shift
  have div : Γ.map Fm.shift ⊢[PRAAx] dvd (Syn.shift P) (pw (Syn.shift T) (Syn.shift k)) := by
    simpa [Fm.shift,Syn.shift,dvd,rem,pw] using hd.shift
  simp only [Syn.shift,subst_root]
  exact .iffI (.impI (project_of_killed _ _ _ _ _ pos.wk div.wk Prf.hyp0))
    (.impI (killed_of_project _ _ _ _ _ pos.wk div.wk Prf.hyp0))

private theorem split_dualAt (R f g : ZB) (N M T P k y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k)) :
    Γ ⊢[PRAAx] Fm.iff (powerCondition f g N T P k y ⋏
      dualAt R f N M P y ⋏ dualAt R g N M P y)
      (dualAt R (rootColumn f g) N M P (pairT (root T k) y) ⋏ complementZero f g N P (root T k) y) := by
  have e := power_iff_complement f g N T P k y hp hd
  have d := LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift.lift T k P hd
  refine .iffI ?_ ?_
  · ipra_enter [h]
    exact .andI (root_dualAt R f g N M P _ y hp.wk h.andE₂.andE₁ h.andE₂.andE₂) (e.wk.iffMp h.andE₁)
  · ipra_enter [h]
    exact .andI (e.wk.iffMpr h.andE₂) (dualAt_of_root R f g N M P _ k y hp.wk d.andE₂.wk h)

theorem split_support_iff (R f g : ZB) (N T P k y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k)) :
    Γ ⊢[PRAAx] Fm.iff (dualSupport R f g N T P k y)
      (splitSupport R f g N P (root T k) y) :=
  split_dualAt R f g N P T P k y hp hd

private theorem image_dualAt (R f : ZB) (N M P y : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] Fm.iff (le one (ZB.testDiv (ZB.action R f) N (ZB.actionArgs N M y) P))
      (dualAt R f N M P y) :=
  .iffI (.impI (ZB.allDots_of_testDiv _ _ _ _ hp.wk Prf.hyp0))
    (.impI (ZB.testDiv_of_allDots _ _ _ _ hp.wk Prf.hyp0))

/-- Given annihilation on the complementary branch, divisibility on
both input columns reduces to divisibility on the lifted branch. -/
theorem split_image (R f g : ZB) (N M T P k y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k)) :
    Γ ⊢[PRAAx] Fm.iff (powerCondition f g N T P k y ⋏
      le one (ZB.testDiv (ZB.action R f) N (ZB.actionArgs N M y) P) ⋏
      le one (ZB.testDiv (ZB.action R g) N (ZB.actionArgs N M y) P))
      (le one (ZB.testDiv (ZB.action R (rootColumn f g)) N (ZB.actionArgs N M (pairT (root T k) y)) P) ⋏
        complementZero f g N P (root T k) y) :=
  Prf.iffTrans (.iffAnd (.iffRefl _) (.iffAnd
      (image_dualAt R f N M P y hp) (image_dualAt R g N M P y hp)))
    ((split_dualAt R f g N M T P k y hp hd).iffTrans
      (.iffAnd (image_dualAt R (rootColumn f g) N M P _ hp).iffSymm (.iffRefl _)))

theorem split_support_closed (R f g : ZB) :
    let N : PTm 5 := var 0
    let T : PTm 5 := var 1
    let P : PTm 5 := var 2
    let k : PTm 5 := var 3
    let y : PTm 5 := var 4
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (le one P ⋏ dvd P (pw T k) ⟶
        Fm.iff (dualSupport R f g N T P k y) (splitSupport R f g N P (root T k) y)) :=
  closeUniv 5 (.impI (split_support_iff _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

#print axioms rootColumn_at
#print axioms root_inDual
#print axioms dual_of_splitSupport
#print axioms split_support_iff
#print axioms split_image
#print axioms split_support_closed

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
