import IPRADerivations.Algebra.DividedPowers.MixedRatio

/-! # Propagate a dilation along a row or a column

Both weights obey the same two recurrences. The only new
factor, 1 − X(r) X(s), belongs to the image of dilation as
soon as the x-coordinate does. Cancel the lower neighbor using
its inverse as a principal unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] {c : TableContext Γ} {p X T : PTm n}

theorem pair_dilation {U V A B : PTm n} (r s : PTm n)
    (hv : Principal c V)
    (dv : IsDilation c p (ofJet c V)) (da : IsDilation c p (ofJet c A))
    (db : IsDilation c p (ofJet c B)) (dx : IsDilation c p (ofJet c X))
    (eq :
      let D z := jetRescaleHom c z (ofJet c X)
      ofJet c U * ofJet c V = ofJet c A ^ 2 * ofJet c B ^ 2 * (1 - D r * D s)) :
    IsDilation c p (ofJet c U) := by
  refine IsDilation.of_mul ?_ dv hv
  rw [eq, sq, sq]
  exact ((da.mul da).mul (db.mul db)).mul
    ((IsDilation.one c p).sub ((dx.rescale r).mul (dx.rescale s)))

theorem mixed_dilation_horizontal (α δ l m : PTm n)
    (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N)
    (dx : IsDilation c p (ofJet c X))
    (pair : ThetaPair c X T (mixedSpeed c.q c.F c.R c.S (succ l) m α)
      (coeffUnit c.q c.F c.R c.S))
    (base : IsDilation c p (ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ one zero)))
    (left : IsDilation c p (ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ l m)))
    (mid : IsDilation c p (ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ (succ l) m))) :
    IsDilation c p (ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ (succ (succ l)) m)) := by
  refine pair_dilation (mixedSpeed c.q c.F c.R c.S (succ l) m α) (coeffUnit c.q c.F c.R c.S)
    (ht.mixed_ratio α δ l m hn) left mid base dx ?_
  exact mixed_ratio_pair c X T α δ _ _ (succ (succ l)) m l m (succ l) m one zero pair
    (mixed_speed_add_one _ _ _ _ _ _ _ c.hq c.hF c.hR)
    (mixed_speed_sub_one _ _ _ _ _ _ _ c.hq c.hF c.hR) (.eqRefl _)
    (mixed_speed_one_zero _ _ _ _ _ c.hq c.hF c.hR).eqSymm
    (mixed_norm_horizontal _ _ _) (mixed_term_horizontal _ _)

theorem mixed_dilation_vertical (α δ l m : PTm n)
    (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N)
    (hα : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) α ≐ α)
    (dx : IsDilation c p (ofJet c X))
    (pair : ThetaPair c X T (mixedSpeed c.q c.F c.R c.S l (succ m) α) α)
    (base : IsDilation c p (ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ zero one)))
    (left : IsDilation c p (ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ l m)))
    (mid : IsDilation c p (ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ l (succ m)))) :
    IsDilation c p (ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ l (succ (succ m)))) := by
  refine pair_dilation (mixedSpeed c.q c.F c.R c.S l (succ m) α) α
    (ht.mixed_ratio α δ l m hn) left mid base dx ?_
  exact mixed_ratio_pair c X T α δ _ _ l (succ (succ m)) l m l (succ m) zero one pair
    (mixed_speed_add_alpha _ _ _ _ _ _ _ c.hq c.hF c.hR hα)
    (mixed_speed_sub_alpha _ _ _ _ _ _ _ c.hq c.hF c.hR hα) (.eqRefl _)
    (mixed_speed_zero_one _ _ _ _ _ c.hq c.hF c.hR hα).eqSymm
    (mixed_norm_vertical _ _ _) (mixed_term_vertical _ _)

#print axioms pair_dilation
#print axioms mixed_dilation_horizontal
#print axioms mixed_dilation_vertical

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
