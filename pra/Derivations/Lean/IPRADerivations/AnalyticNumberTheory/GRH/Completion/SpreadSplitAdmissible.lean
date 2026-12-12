import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitReorder

/-! Check a dual restriction on every support word. An accepted
group element is a change of basis for which the transformed
trace functional agrees with the selected multiple of L. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_elim all_cases all_fail)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadClassMass (unitPhase subst_unitPhase unit_hit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lhs (L : PTm 2) (p z d i : PTm n) := rem (inst2 L i z * succ (rem d (pred p))) p

def rhs (A X : PTm 2) (p N s z d g i : PTm n) :=
  let r := groupWord p N s g
  let x := inst2 X (quo d (pred p)) z
  tracePair p N s (twoSided p N s (reciprocal p N s r) r x) (inst2 A i z)

def checkAt (A L X : PTm 2) : PTm 2 :=
  let g := fstT (sndT (var 1))
  let d := fstT (var 1)
  let w := sndT (sndT (var 1))
  let z := sndT w
  let k := fstT w
  let p := fstT (fstT k)
  eqb (lhs L p z d (var 0)) (rhs A X p (sndT (fstT k)) (sndT k) z d g (var 0))

def accepted (A L X : PTm 2) (V d g w : PTm n) :=
  allB (checkAt A L X) V (pairT d (pairT g w))

ipra_subst lhs [rem,subst_ap2]
ipra_subst rhs [quo,subst_ap2]
ipra_subst accepted [allB,subst_ap2]

theorem check_at (A L X : PTm 2) (p N s z d g i : PTm n) :
    Γ ⊢[PRAAx] inst2 (checkAt A L X) i (pairT d (pairT g (data p N s z))) ≐
      eqb (lhs L p z d i) (rhs A X p N s z d g i) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT d (pairT g (data p N s z))] (checkAt A L X) ≐ _
  simp only [checkAt,subst_eqb,subst_lhs,subst_rhs,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [data,parameters,subst_eqb,subst_lhs,subst_rhs]

theorem agrees (A L X : PTm 2) (p N s V z d g i : PTm n)
    (h : Γ ⊢[PRAAx] accepted A L X V d g (data p N s z) ≐ one) (hi : Γ ⊢[PRAAx] lt i V) :
    Γ ⊢[PRAAx] lhs L p z d i ≐ rhs A X p N s z d g i := by
  have e := Foundations.BoundedReflection.all_elim (checkAt A L X) h hi
  exact eq_of_eqb_ne (.impI (e.wk.impE ((check_at A L X _ _ _ _ _ _ _).eqTrans .hyp0)))

theorem accepts (A L X : PTm 2) (p N s V z d g : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift V) ⟶
      lhs L (Syn.shift p) (Syn.shift z) (Syn.shift d) (var 0) ≐
      rhs A X (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift z)
        (Syn.shift d) (Syn.shift g) (var 0))) :
    Γ ⊢[PRAAx] accepted A L X V d g (data p N s z) ≐ one := by
  refine Foundations.BoundedReflection.all_intro (checkAt A L X) ?_
  ipra_enter [hi] using [subst_data]
  exact nz_of_one ((check_at A L X _ _ _ _ _ _ _).eqTrans (eqb_of_eq (h.allOpen.wk.impE hi)))

#print axioms check_at
#print axioms agrees
#print axioms accepts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
