import IPRADerivations.Foundations.PowerStaircaseExponent

/-! # A common scale for triangular Gaussian binomial tables

For z = p^b and q = z² the factor z^((T+1)i) times the staircase in
row i is p raised to b(Ti+i²). Multiplying each row by the missing
power gives the same scale p^μ. In a signed entry, the coefficient
can include the alternating sign and the Gaussian binomial factor.
No lower bound on the rank N is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Combinatorics.GaussianBinomialScaling

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase square_radix)
open LeanProofs.IPRA.Foundations.TriangleWeights (tri subst_tri)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowExponent (b T i : PTm n) := b*(T*i+i*i)
def padding (μ b T i : PTm n) := monus μ (rowExponent b T i)
def entryExponent (μ b T N i j : PTm n) :=
  padding μ b T i + b*N*monus i j + two*b*tri j

ipra_subst rowExponent
ipra_subst padding [subst_rowExponent]
ipra_subst entryExponent [subst_padding,subst_tri,two]

variable {p z q b h T B μ r i j : PTm n}

theorem row_power (i : PTm n) (hz : Γ ⊢[PRAAx] z ≐ pw p b)
    (hq : Γ ⊢[PRAAx] q ≐ z*z) (hh : Γ ⊢[PRAAx] h ≐ succ T) :
    Γ ⊢[PRAAx] pw z (h*i) * staircase q i ≐ pw p (rowExponent b T i) := by
  have ex : Γ ⊢[PRAAx] b*(succ T*i) + two*b*tri i ≐ rowExponent b T i := by
    ipra_lc [rowExponent,tri,two] 𝔞 b * natEq (SumLinear.tri (Γ := Γ) i zero)
  have left := (congrAp2 powF (congrMul hh (.eqRefl i)) hz).eqTrans (pw_pow _ _ _)
  exact (congrMul left (square_radix i hz hq)).eqTrans
    ((pw_add p _ _).eqSymm.eqTrans (congrAp2 powF ex (.eqRefl p)))

theorem rowExponent_le_box (b : PTm n) (hi : Γ ⊢[PRAAx] le i r)
    (hr : Γ ⊢[PRAAx] le r T) :
    Γ ⊢[PRAAx] le (rowExponent b T i) (b*(T*r+T*r)) :=
  mul_le_mul_left b (Common.add_le_add (mul_le_mul_left T hi)
    (Common.mul_le_mul (le_trans hi hr) hi))

theorem rowExponent_le (hi : Γ ⊢[PRAAx] le i r) (hr : Γ ⊢[PRAAx] le r T)
    (hb : Γ ⊢[PRAAx] le (two*b) B) :
    Γ ⊢[PRAAx] le (rowExponent b T i) (B*r*T) :=
  le_trans (rowExponent_le_box b hi hr)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right T (mul_le_mul_right r hb)))

theorem common_power (hz : Γ ⊢[PRAAx] z ≐ pw p b) (hq : Γ ⊢[PRAAx] q ≐ z*z)
    (hh : Γ ⊢[PRAAx] h ≐ succ T) (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ) :
    Γ ⊢[PRAAx] pw p (padding μ b T i) * (pw z (h*i) * staircase q i) ≐ pw p μ := by
  refine (congrMul (.eqRefl _) (row_power i hz hq hh)).eqTrans ?_
  exact (mul_comm _ _).eqTrans ((pw_add p _ _).eqSymm.eqTrans
    (congrAp2 powF (eq_add_of_le cover).eqSymm (.eqRefl p)))

/-- Rescale a signed identity for one entire row. -/
theorem scale_row {x y : ZT n} (hz : Γ ⊢[PRAAx] z ≐ pw p b)
    (hq : Γ ⊢[PRAAx] q ≐ z*z) (hh : Γ ⊢[PRAAx] h ≐ succ T)
    (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ)
    (raw : Γ ⊢[PRAAx] ZT.eq x (ZT.ofNat (pw z (h*i) * staircase q i) * y)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pw p (padding μ b T i)) * x) (ZT.ofNat (pw p μ) * y) := by
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_eq raw]
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,← natEq (common_power hz hq hh cover),Q.mk_mul,map_mul]
  ring

theorem entry_power (μ T N i j : PTm n) (hz : Γ ⊢[PRAAx] z ≐ pw p b)
    (hq : Γ ⊢[PRAAx] q ≐ z*z) :
    Γ ⊢[PRAAx] pw p (padding μ b T i) * (pw z (N*monus i j) * staircase q j) ≐
      pw p (entryExponent μ b T N i j) := by
  refine (congrMul (.eqRefl _) (congrMul (congrAp2 powF (.eqRefl _) hz)
    (square_radix j hz hq))).eqTrans ?_
  unfold entryExponent
  ipra_pow_eq

/-- The signed factor c passes unchanged through the rescaling. -/
theorem scale_entry (μ T N i j : PTm n) (c : ZT n) (hz : Γ ⊢[PRAAx] z ≐ pw p b)
    (hq : Γ ⊢[PRAAx] q ≐ z*z) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pw p (padding μ b T i)) *
      (c * ZT.ofNat (pw z (N*monus i j)) * ZT.ofNat (staircase q j)))
      (c * ZT.ofNat (pw p (entryExponent μ b T N i j))) := by
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,← natEq (entry_power μ T N i j hz hq),Q.mk_mul,map_mul]
  ring

/-- Exact balance of the row, column and shift exponents on the triangle. -/
theorem entry_balance (N : PTm n) (hj : Γ ⊢[PRAAx] le j i)
    (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ) :
    Γ ⊢[PRAAx] entryExponent μ b T N i j + b*succ T*i + b*monus i j*(i+j) ≐
      μ + b*monus i j*succ N := by
  ipra_lc [entryExponent,padding,rowExponent,tri,two] -natEq (eq_add_of_le cover) +
    𝔞 b * natEq (SumLinear.tri (Γ := Γ) j zero) +
    𝔞 b * (1 - 𝔞 i - 𝔞 j) * natEq (eq_add_of_le hj)

#print axioms row_power
#print axioms rowExponent_le_box
#print axioms rowExponent_le
#print axioms common_power
#print axioms scale_row
#print axioms entry_power
#print axioms scale_entry
#print axioms entry_balance

end LeanProofs.IPRA.Combinatorics.GaussianBinomialScaling
