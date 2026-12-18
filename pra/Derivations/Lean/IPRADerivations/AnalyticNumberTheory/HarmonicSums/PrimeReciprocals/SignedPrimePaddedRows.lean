import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePadding
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeClearedFamily
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLiftComparison

/-! # Enlarging the finite precision of a lift diagram

A constant nonnegative row gives an arbitrary lower bound on the
unsigned size as soon as the prime range includes two. Add both signs
of this row to each lift charge. Neither the local image test nor the
prime majorant changes. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimePadding

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalDeterminantProduct (weighted_value primeMajorant)
open GRH.TerminalEmbeddingSource (fees)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalGainWeight (mask size)
open PhiLower (prime_two)
open PolynomialBisection (zle_congr)
open RationalLiftCompression (Lift Partner)
open SignedPrimeHeight (LiftComparison row row_at)
open Valuation (isP isP_of_prime)
open FactorVector (subst_isP)

variable {Γ : List (Fm PTm 1)} {N : PTm 1} {R V : ZB}

def constant (Z : PTm 1) : ZB := ⟨scalarAt Z (var 1),zero⟩

theorem constant_size (Z : PTm 1) (hi : Γ ⊢[PRAAx] lt two N) :
    Γ ⊢[PRAAx] le Z (size (constant Z) N (var 0)) := by
  have term := term_le_sum (x := var 0) ((constant Z).pos*mask) hi
  have val : Γ ⊢[PRAAx] inst2 ((constant Z).pos*mask) two (var 0) ≐ Z := by
    rw [inst2_mul]
    simp only [constant,mask,inst2,subst_isP,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,
      Matrix.cons_val_one,at_variable]
    exact (congrMul (.eqRefl _) (isP_of_prime prime_two)).eqTrans (Common.mul_one_right _)
  exact le_trans (le_congr val (.eqRefl _) term) (le_add_left _ _)

theorem padded_size (Z : PTm 1) (m : PTm 1) (V : ZB) (hi : Γ ⊢[PRAAx] lt two N)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (two*Z) (size (fees (reserve V (constant Z)) one m) N (var 0)) := by
  have h := size_reserve (Γ := Γ) V (constant Z) m N (var 0)
  rw [at_variable] at h
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _)
    (Common.mul_le_mul (mul_le_mul_left two hm) (constant_size Z hi))) h

variable {n : ℕ} {Δ : List (Fm PTm n)}

theorem weighted_reserve (R W : ZB) (w : PTm 2) (i x : PTm n) :
    ZT.toZ Δ ((weighted (reserve R W) w).val i x) = ZT.toZ Δ ((weighted R w).val i x) := by
  rw [weighted_value,weighted_value,ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq (reserve_at R W i x)]

theorem reserve_majorant (W : ZB) (h : Γ ⊢[PRAAx] primeMajorant (row R one) V N) :
    Γ ⊢[PRAAx] primeMajorant (row (reserve R W) one) V N := by
  unfold primeMajorant
  ipra_enter [hi,hp]
  refine zle_congr ?_ rfl ((h.allOpen.wk.wk.impE hi).impE hp)
  rw [row_at,row_at,weighted_reserve]

theorem reserve_images {L : Lift 2} {P : Partner 2} {D D' t t' : PTm 2}
    {p m S x y u r z : PTm n} (W : ZB)
    (h : Δ ⊢[PRAAx] L.images P D D' t t' (weighted R one) p m S x y u r z) :
    Δ ⊢[PRAAx] L.images P D D' t t' (weighted (reserve R W) one) p m S x y u r z := by
  refine .allI (.impI ?_)
  have e := h.allOpen.wk.impE Prf.hyp0
  dsimp only [Lift.image] at e ⊢
  ipra_rcases e as ⟨g,g',ρ,M,a,b,c,q,f,v,pair,cost⟩
  exact .andI g (.andI g' (.andI ρ (.andI M (.andI a (.andI b (.andI c
    (.andI q (.andI f (.andI v (.andI pair (zle_congr rfl (weighted_reserve _ _ _ _ _).symm cost)))))))))))

theorem reserve_charged {U : LiftComparison} {X Y : SignedPrimeHeight.Fiber}
    {D : List (Fm PTm 2)} {m S : PTm 1} (W : ZB)
    (h : D ⊢[PRAAx] U.charged X Y R m S) :
    D ⊢[PRAAx] U.charged X Y (reserve R W) m S := by
  refine .andI h.andE₁ (.andI h.andE₂.andE₁ (.allI (.impI ?_)))
  have cost := h.andE₂.andE₂.allOpen.wk.impE Prf.hyp0
  exact zle_congr rfl (weighted_reserve _ _ _ _ _).symm cost

theorem reserve_matrices {U : LiftComparison} {m v S : PTm 1} {test : Fm PTm 2} (W : ZB)
    (h : Γ ⊢[PRAAx] U.matrices V R v m S N test) :
    Γ ⊢[PRAAx] U.matrices V (reserve R W) v m S N test := by
  refine .allI (.impI (.impI ?_))
  have e := (h.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  ipra_rcases e as ⟨a,b,c,d,t,i⟩
  exact .andI a (.andI b (.andI c (.andI d (.andI t (reserve_charged W i)))))

#print axioms padded_size
#print axioms reserve_majorant
#print axioms reserve_charged
#print axioms reserve_matrices

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimePadding
