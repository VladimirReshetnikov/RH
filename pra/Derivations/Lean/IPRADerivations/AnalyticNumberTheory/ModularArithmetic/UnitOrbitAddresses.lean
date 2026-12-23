import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitShift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitMinimum
import IPRADerivations.Foundations.FamilyComposition

/-! # An address for each orbit of a modular unit

A single bounded family serves both as the address map for grouping
sums and as the table used to prove invariance under every power. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence entry subst_entry)
open LeanProofs.IPRA.Foundations.FamilyComposition (mapFamily map_family_at)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def parameters (D a x : PTm n) := pairT D (pairT a x)
ipra_subst parameters

def address (f : PTm 2) : PTm 2 :=
  rep f (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem address_at (f : PTm 2) (D a x s : PTm n) :
    Γ ⊢[PRAAx] inst2 (address f) s (parameters D a x) ≐ rep f D a x s := by
  ipra_eval [address,parameters,subst_rep]

theorem bounded (f : PTm 2) (x : PTm n) {D a : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi D)) ⟶
      lt (inst2 (address f) (var 0) (Syn.shift (parameters D a x))) (Syn.shift (phi D))) := by
  ipra_enter [hs] with [hD] using [subst_parameters,phi,subst_ap2]
  ipra_scope s sh Δ shifting [x]
  have w := rep_spec f x' hD (shift_coprime cop).wk hs
  exact lt_congr (address_at _ _ _ _ _).eqSymm (.eqRefl _) w.andE₂.andE₂.andE₁

/-- Read g at the chosen representative of each orbit. -/
def assign (f g : PTm 2) (D a x y : PTm n) :=
  sequence (mapFamily g (address f)) (phi D) (pairT y (parameters D a x))
ipra_subst assign [subst_sequence,phi,subst_ap2,subst_parameters]

theorem assign_at (f g : PTm 2) (D a x y s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry (assign f g D a x y) s ≐ inst2 g (rep f D a x s) y :=
  (sequence_decode _ hs).eqTrans ((map_family_at _ _ _ _ _).eqTrans
    (congrInst2 g (address_at f D a x s) (.eqRefl _)))

theorem assign_fixed (f g : PTm 2) (x y : PTm n) {D a : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one) :
    Γ ⊢[PRAAx] invariantUnder D a (assign f g D a x y) := by
  unfold invariantUnder
  ipra_enter [hs] with [hD] using [subst_assign]
  ipra_scope s sh Δ shifting [x]
  have unit := (shift_coprime cop).wk (ψ := lt s (phi (Syn.shift D)))
  have ht := (unit_action_of_coprime hD unit hs).andE₁
  exact (assign_at _ _ _ _ _ _ _ ht).eqTrans
    ((congrInst2 g (shift_rep f x' hD unit hs) (.eqRefl _)).eqTrans (assign_at _ _ _ _ _ _ _ hs).eqSymm)

theorem rep_power (f : PTm 2) (x i : PTm n) {D a s : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] rep f D a x (site D a s i) ≐ rep f D a x s :=
  (assign_at f (var 0) D a x zero _ (site_lt i hD cop hs)).eqSymm.eqTrans
    ((invariant_power i hD cop (assign_fixed f (var 0) x zero hD cop) hs).eqTrans
      (assign_at f (var 0) D a x zero _ hs))

#print axioms address_at
#print axioms bounded
#print axioms assign_at
#print axioms assign_fixed
#print axioms rep_power

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit
