import IPRADerivations.DiophantineNumberTheory.SignedQuotients
import IPRADerivations.Foundations.GapDecision

/-!
# Enumerating integers around a signed quotient

The forward offsets are 0, 1, 2, … and the backward offsets start at −1 and decrease by one.
Subtracting the quotient translates both enumerations by the same amount.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientOffsets

open_ipra
open SignedEuclidean (quotient subst_quotient)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_neg zabs_congr zabs_tri)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stepIndex (back : Bool) (j : PTm n) : ZT n :=
  if back then -(ZT.ofNat (succ j)) else ZT.ofNat j

def mode (back : Bool) (N : PTm n) (b : ZT n) (j : PTm n) : ZT n :=
  -quotient b N + stepIndex back j

theorem subst_stepIndex {m : ℕ} (σ : Fin n → PTm m) (back : Bool) (j : PTm n) :
    (stepIndex back j).subst σ = stepIndex back (Syn.subst σ j) := by
  cases back <;> simp only [stepIndex,Bool.false_eq_true,ite_false,ite_true,ZT.subst_neg,ZT.subst_ofNat,PTm.subst_succ]

theorem subst_mode {m : ℕ} (σ : Fin n → PTm m) (back : Bool) (N : PTm n) (b : ZT n) (j : PTm n) :
    (mode back N b j).subst σ = mode back (Syn.subst σ N) (b.subst σ) (Syn.subst σ j) := by
  simp only [mode,ZT.subst_add,ZT.subst_neg,subst_quotient,subst_stepIndex]

theorem same_mode (back : Bool) (N j : PTm n) (b b' : ZT n)
    (same : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient b' N)) :
    Γ ⊢[PRAAx] ZT.eq (mode back N b j) (mode back N b' j) := by
  ipra_lc [mode] -ZT.toZ_eq same

theorem mode_translate (back : Bool) (N j : PTm n) (b v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (mode back N (b+ZT.ofNat N*v) j+v) (mode back N b j) := by
  ipra_lc [mode] -ZT.toZ_eq (SignedQuotients.quotient_shift N b v hN)

/-- Each half enumerates the absolute size of its offsets up to a unit. -/
theorem step_bounds (back : Bool) (j : PTm n) :
    Γ ⊢[PRAAx] le j (zabs (stepIndex back j)) ⋏ le (zabs (stepIndex back j)) (succ j) := by
  cases back
  · have e := zabs_ofNat (Γ := Γ) j
    exact .andI (le_congr (.eqRefl _) e.eqSymm (le_refl _)) (le_congr e.eqSymm (.eqRefl _) (le_succ_self j))
  · have e := (zabs_neg (Γ := Γ) (ZT.ofNat (succ j))).eqTrans (zabs_ofNat (succ j))
    exact .andI (le_congr (.eqRefl _) e.eqSymm (le_succ_self j)) (le_congr e.eqSymm (.eqRefl _) (le_refl _))

theorem mode_bound (back : Bool) (N j : PTm n) (b : ZT n) :
    Γ ⊢[PRAAx] le (zabs (mode back N b j)) (zabs (quotient b N)+succ j) := by
  have h := zabs_tri (Γ := Γ) (ZT.toZ_add (-quotient b N) (stepIndex back j))
  exact le_trans h (Common.add_le_add (le_congr (zabs_neg _).eqSymm (.eqRefl _) (le_refl _))
    (step_bounds back j).andE₂)

theorem index_bound (back : Bool) (N j : PTm n) (b : ZT n) :
    Γ ⊢[PRAAx] le j (zabs (quotient b N)+zabs (mode back N b j)) := by
  have e : Γ ⊢[PRAAx] ZT.eq (quotient b N+mode back N b j) (stepIndex back j) := by ipra_lc [mode]
  exact le_trans (step_bounds back j).andE₁
    (le_congr (zabs_congr (ZT.toZ_eq e)) (.eqRefl _) (zabs_tri (ZT.toZ_add _ _)))

#print axioms same_mode
#print axioms mode_translate
#print axioms mode_bound
#print axioms index_bound

end LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientOffsets
