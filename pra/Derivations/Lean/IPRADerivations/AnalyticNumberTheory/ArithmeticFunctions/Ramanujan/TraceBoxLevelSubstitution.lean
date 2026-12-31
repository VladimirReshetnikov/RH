import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLevelMean

/-! # Substitution in the arithmetic data of a principal level

Substitute the same parameters into the generator and both pairs of
integer witnesses. This keeps the level fixed when subsequent point
codes depend on additional inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra
open QuadraticPrimitive (disc inverse)

variable {n m : ℕ} {Γ : List (Fm PTm n)} {T P M l : PTm n} {π : QT n}

theorem LevelData.subst (data : LevelData Γ T P M l π) (σ : Fin n → PTm m) :
    LevelData (Γ.map (fun ψ => ψ.subst σ)) (Syn.subst σ T) (Syn.subst σ P)
      (Syn.subst σ M) (Syn.subst σ l) ⟨π.re.subst σ,π.im.subst σ⟩ := by
  obtain ⟨hp,hm,hn,⟨A,B,hb⟩,⟨e,h,hd⟩,hc,ht⟩ := data
  refine ⟨?_,?_,?_,⟨A.subst σ,B.subst σ,?_⟩,⟨e.subst σ,h.subst σ,?_⟩,?_,?_⟩
  · simpa only [subst_le,one,PTm.subst_succ,PTm.subst_zero] using hp.subst σ
  · simpa only [subst_le,one,PTm.subst_succ,PTm.subst_zero] using hm.subst σ
  · simpa [HermitianForms.norm,one] using hn.subst σ
  · simpa [one] using hb.subst σ
  · simpa [inverse,disc,TraceForm.disc,one] using hd.subst σ
  · simpa only [Fm.subst_eq,Gcd.subst_gcd,PTm.subst_mul,one,PTm.subst_succ,PTm.subst_zero]
      using hc.subst σ
  · simpa only [dvd,rem,pw,Fm.subst_eq,subst_ap2,PTm.subst_zero] using ht.subst σ

#print axioms LevelData.subst

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
