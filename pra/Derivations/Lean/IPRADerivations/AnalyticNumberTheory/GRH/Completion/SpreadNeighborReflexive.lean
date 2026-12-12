import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDescent

/-! The double annihilator of a cyclic span over Z/p² is that
span. For the nontrivial direction it suffices to test the sparse
inputs in SpreadNeighborTest. The reconstructed coefficient is
computed by the same reverse scan as the neighbor label. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborReflexive

open_ipra
open SpreadNeighborNormalize (inverse subst_inverse two_square unit_pivot)
open SpreadNeighborPivot (index scan found missed silent subst_index)
open SpreadNeighborTag (choose yes no divide divide_at subst_choose)
open SpreadNeighborTest (detects subst_detects)
open SpreadNeighborDescent (at_index descend forced)
open SpreadNeighborPlaces (multiple)
open PowerResidue (res res_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ratio (v w : PTm 2) (p B i x y : PTm n) :=
  let j := index v p i x
  inst2 w j y * inverse (inst2 v j x) B

def coefficient (v w : PTm 2) (p i x y : PTm n) :=
  choose v p i x (ratio v w p (p*p) i x y)
    (ratio (divide v) (divide w) p p i (pairT p x) (pairT p y))

ipra_subst ratio [subst_index,subst_inverse]
ipra_subst coefficient [subst_choose,subst_ratio]

private theorem original {B d a : PTm n} (hB : Γ ⊢[PRAAx] le two B)
    (cop : Γ ⊢[PRAAx] gcd d B ≐ one) :
    Γ ⊢[PRAAx] rem (one*a) B ≐ rem (res d B a*d) B := by
  ipra_rw [one_mul,mul_comm (res d B a) d]
  exact (res_spec hB cop).eqSymm

private theorem inferred {B d a b c : PTm n} (hB : Γ ⊢[PRAAx] le two B)
    (e : Γ ⊢[PRAAx] rem (one*b) B ≐ rem (res d B a*c) B) :
    Γ ⊢[PRAAx] rem b B ≐ rem (c * inverse d B * a) B := by
  refine (congrAp2 remF (one_mul b).eqSymm (.eqRefl _)).eqTrans (e.eqTrans ?_)
  refine (congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans ?_
  exact (Euler.rem_mul_rem hB _ _).eqTrans (congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl _))

private theorem divided (v w : PTm 2) (p i x y t : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (h : Γ ⊢[PRAAx] detects v w p i x y)
    (all : Γ ⊢[PRAAx] silent v p i x) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    let V := divide v
    let U := divide w
    let X := pairT p x
    let Y := pairT p y
    Γ ⊢[PRAAx] rem (inst2 U t Y) p ≐ rem (ratio V U p p i X Y*inst2 V t X) p := by
  intro V U X Y
  ipra_rcases lt_or_le (scan V p i X) (succ i) as hit | miss with [hp,h,all,ht]
  · have a := found V _ _ _ hit
    have hj := Common.succ_le_succ a.andE₁
    have cop := (unit_pivot hp a.andE₂.andE₁).andE₁
    exact inferred hp.andE₁ (descend v w _ _ _ _ _ _ _ _ hp.andE₁ h all ht hj
      (original hp.andE₁ cop))
  · have zeroRow := at_index V _ _ _ _ (missed V _ _ _ miss) ht
    have e : le (succ i) (scan V p i X) :: Γ ⊢[PRAAx] rem (one*inst2 V t X) p ≐ rem (zero*inst2 V t X) p := by
      ipra_rw [one_mul,zero_mul,rem_zero,zeroRow]
    have q := descend v w _ _ _ _ one t zero t hp.andE₁ h all ht ht e
    ipra_rw [one_mul,zero_mul,rem_zero] at q
    refine q.eqTrans ?_
    refine .eqTrans ?_ (Euler.rem_mul_rem hp.andE₁ _ _)
    ipra_rw [zeroRow,mul_zero,rem_zero]

theorem entry (v w : PTm 2) (p i x y t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] detects v w p i x y) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 w t y) (p*p) ≐ rem (coefficient v w p i x y*inst2 v t x) (p*p) := by
  unfold coefficient
  ipra_rcases lt_or_le (scan v p i x) (succ i) as hit | miss with [hp,h,ht]
  · ipra_rw [yes _ _ hit]
    have a := found v _ _ _ hit
    have hj := Common.succ_le_succ a.andE₁
    have cop := (unit_pivot hp a.andE₂.andE₁).andE₂
    have big := two_square hp.andE₁
    exact inferred big (SpreadNeighborTest.compare v w _ _ _ _ _ _ _ _ hp.andE₁ h ht hj
      (original big cop))
  · ipra_rw [no _ _ miss]
    have all := missed v _ _ _ miss
    have z := at_index v _ _ _ _ all ht
    have d := divided v w p i x y t hp h all ht
    dsimp only at d
    ipra_rw [divide_at w p t y,divide_at v p t x] at d
    exact SpreadNeighborScale.lift_entry hp.andE₁ (forced v w _ _ _ _ _ hp.andE₁ h ht z) z d

theorem double_annihilator (v w : PTm 2) (p i x y : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (h : Γ ⊢[PRAAx] detects v w p i x y) :
    Γ ⊢[PRAAx] multiple v w p i x y (coefficient v w p i x y) := by
  ipra_enter [ht] with [hp,h] using [Fermat.subst_prime,subst_detects,subst_coefficient]
  exact entry _ _ _ _ _ _ _ hp h ht

#print axioms double_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborReflexive
