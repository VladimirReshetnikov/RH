import IPRADerivations.Algebra.FiniteFields.Words.UnitPowerVector
import IPRADerivations.Algebra.FiniteFields.Words.UnitPowerInputs
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitSigns

/-! # From one signed value per orbit to both polynomial evaluations

Take one test at each orbit representative for multiplication by p².
For every reduced residue label, the even and odd Frobenius iterates
supply the two equations that separate the coefficient words. The
representatives for the two equations need not be the same. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField (power subst_power signedValue subst_signedValue
  signed_zero_even signed_zero_odd signed_zero_parts)
open WordField.OrbitRead (scan)
open ReducedResidues.UnitOrbit (leader subst_leader cycleCount subst_cycleCount even_label odd_label)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H z b D x A C L s : PTm n} {f : PTm 2}

def test (f : PTm 2) (p d H z b D x A C L : PTm n) :=
  let t := leader f (Syn.shift D) (Syn.shift (p*p)) (Syn.shift x) (var 0)
  let y := point (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift z) (Syn.shift D) t
  Fm.all (lt (var 0) (Syn.shift (cycleCount f D (p*p) x)) ⟶
    signedValue (Syn.shift p) (Syn.shift d) (Syn.shift H) y (Syn.shift b)
      (Syn.shift A) (Syn.shift C) (Syn.shift L) ≐ zero)

ipra_subst test [subst_signedValue,subst_point,subst_leader,subst_cycleCount,Syn.shift,Syn.subst_subst]

theorem test_at {j : PTm n} (e : Γ ⊢[PRAAx] test f p d H z b D x A C L)
    (hj : Γ ⊢[PRAAx] lt j (cycleCount f D (p*p) x)) :
    let t := leader f D (p*p) x j
    Γ ⊢[PRAAx] signedValue p d H (point p d H z D t) b A C L ≐ zero := by
  ipra_elim e at j with [hj] using [test,subst_signedValue,subst_point,subst_leader,subst_cycleCount]

theorem two_values (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D)
    (e : Γ ⊢[PRAAx] test f p d H z b D x A C L) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let y := point p d H z D s
    Γ ⊢[PRAAx] signedValue p d H y b A C L ≐ zero ⋏
      signedValue p d H y (power p d H b p) A C L ≐ zero := by
  unfold signedOrbit at cfg
  ipra_rcases cfg as ⟨h,hz,ord,hD,cop,hb,flip,_⟩
  intro y
  refine .andI ?_ ?_
  · ipra_rcases even_label f x hD cop hs as ⟨hj,_,eq⟩
    have h0 := signed_zero_even h hz ord hb flip (test_at e hj)
      (ReducedResidues.UnitOrbit.offset f D (p*p) x s)
    ipra_rw [eq] at h0 using [subst_power,subst_signedValue]
    exact h0
  · ipra_rcases odd_label f x hD cop hs as ⟨hj,_,eq⟩
    have h1 := signed_zero_odd h hz ord hb flip (test_at e hj)
      (ReducedResidues.UnitOrbit.offset f D (p*p) x (ReducedResidues.UnitOrbit.previous D p s))
    ipra_rw [eq] at h1 using [subst_power,subst_signedValue]
    exact h1

theorem two_scans (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D)
    (e : Γ ⊢[PRAAx] test f p d H z b D x A C L) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let y := point p d H z D s
    Γ ⊢[PRAAx] scan p d H y A L L ≐ zero ⋏ scan p d H y C L L ≐ zero := by
  intro y
  have eq := two_values cfg e hs
  unfold signedOrbit at cfg
  ipra_rcases cfg as ⟨h,_,_,_,_,hb,_,ne⟩
  exact signed_zero_parts h hb (WordField.power_lt h b p) ne eq.andE₁ eq.andE₂

#print axioms test_at
#print axioms two_values
#print axioms two_scans

end LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers
