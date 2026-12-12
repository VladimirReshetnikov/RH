import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiIndex
import IPRADerivations.Analysis.Names.LogisticName

/-! Scaling signed period coordinates preserves centering and scales the
computed residues by the same positive factor as their modulus. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCoordinateScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (quotient remainder borrow residue subst_borrow subst_residue natural_divmod positive_form)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LogisticName (monus_scale)
open TerminalVacuumJacobiIndex (mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def scaled (m : PTm n) (a : ZT n) : ZT n := ⟨m*a.pos,m*a.neg⟩

theorem signed_scale (m : PTm n) (a : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (scaled m a) (ZT.ofNat m*a) := by
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [scaled, ZT.toZ]
  ipra_simps
  ring

private theorem natural_scale (m N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] (quo (m*x) (m*N) ≐ quo x N) ⋏ (rem (m*x) (m*N) ≐ m*rem x N) := by
  have source := natural_divmod x N hN
  have pos := positive_form (m*N) (Common.one_le_mul _ _ hm hN)
  refine div_mod_unique_at pos ?_ (Order.mul_lt_mul_left hm source.andE₂)
  ipra_lc 𝔞 m*natEq source.andE₁

private theorem borrow_scale (m a b : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] borrow (m*a) (m*b) ≐ borrow a b := by
  refine .orE (lt_or_le a b) ?_ ?_
  · have side : lt a b :: Γ ⊢[PRAAx] lt a b := Prf.hyp0
    exact (sg_lt (Order.mul_lt_mul_left hm.wk side)).eqTrans (sg_lt side).eqSymm
  · have side : le b a :: Γ ⊢[PRAAx] le b a := Prf.hyp0
    exact (sg_le (mul_le_mul_left m side)).eqTrans (sg_le side).eqSymm

private theorem residue_scale (m N a b : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] residue (m*a) (m*b) (m*N) ≐ m*residue a b N := by
  have first : Γ ⊢[PRAAx] m*a+borrow (m*a) (m*b)*(m*N) ≐ m*(a+borrow a b*N) := by
    ipra_lc 𝔞 m*𝔞 N*natEq (borrow_scale m a b hm)
  unfold residue
  have rewrite : Γ ⊢[PRAAx] monus (m*a+borrow (m*a) (m*b)*(m*N)) (m*b) ≐
      monus (m*(a+borrow a b*N)) (m*b) := by
    ipra_congr (monus (var 0) (var 1) : PTm 2) with [first,.eqRefl _]
  exact rewrite.eqTrans (monus_scale _ _ _)

/-- The actual signed quotient is unchanged and the signed remainder
scales exactly, including the negative and zero-remainder cases. -/
theorem euclidean_scale (m N : PTm n) (a : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (quotient (scaled m a) (m*N)) (quotient a N) ⋏
      (remainder (scaled m a) (m*N) ≐ m*remainder a N) := by
  have left := natural_scale m N a.pos hm hN
  have right := natural_scale m N a.neg hm hN
  let r := rem a.pos N
  let s := rem a.neg N
  have bor : Γ ⊢[PRAAx] borrow (rem (m*a.pos) (m*N)) (rem (m*a.neg) (m*N)) ≐ borrow r s := by
    have first : Γ ⊢[PRAAx] borrow (rem (m*a.pos) (m*N)) (rem (m*a.neg) (m*N)) ≐ borrow (m*r) (m*s) := by
      ipra_congr (borrow (var 0) (var 1) : PTm 2) with [left.andE₂,right.andE₂] using [subst_borrow]
    exact first.eqTrans (borrow_scale m r s hm)
  refine .andI ?_ ?_
  · apply ZT.derive
    simp only [quotient, scaled, ZT.toZ]
    ipra_simps
    linear_combination natEq left.andE₁-natEq right.andE₁-natEq bor
  · have first : Γ ⊢[PRAAx] residue (rem (m*a.pos) (m*N)) (rem (m*a.neg) (m*N)) (m*N) ≐
        residue (m*r) (m*s) (m*N) := by
      ipra_congr (residue (var 0) (var 1) (var 2) : PTm 3) with [left.andE₂,right.andE₂,.eqRefl _] using [subst_residue]
    exact first.eqTrans (residue_scale m N r s hm)

/-- Both literal centered mode addresses are invariant under a
positive common rescaling of the rational chart point. -/
theorem mode_scale (back : Bool) (m N j : PTm n) (b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (mode back (m*N) (scaled m b) j) (mode back N b j) := by
  ipra_lc [mode] -ZT.toZ_eq (euclidean_scale m N b hm hN).andE₁

#print axioms euclidean_scale
#print axioms mode_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCoordinateScale
