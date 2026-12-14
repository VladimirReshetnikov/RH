import IPRADerivations.Algebra.DividedPowers.TableProduct
import IPRADerivations.Foundations.SequenceEntries

/-! # Products of two projections from derivative histories

Decode arbitrary reader programs before taking their binomial
convolution. The product is itself a reader on the paired inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_mul_read (f g : PTm 2) (q F R S N A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (tableMul q F R S N (sequence f N A) (sequence g N B)) i ≐
      binomialConvolution f g q F R S A B i :=
  (table_mul_at _ _ _ _ _ _ _ _ hi).eqTrans (binomial_convolution_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (table_read f _ _ _ hi) (table_read g _ _ _ hi))

theorem table_mul_sequence (f g : PTm 2) (q F R S N A B : PTm n) :
    Γ ⊢[PRAAx] tableMul q F R S N (sequence f N A) (sequence g N B) ≐
      sequence (binomialProductBody f g) N (productData q F R S A B) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_tableMul,subst_sequence,subst_productData]
  exact (table_mul_read f g _ _ _ _ _ _ _ _ hi).eqTrans
    ((sequence_decode _ hi).eqTrans (binomial_product_at f g _ _ _ _ _ _ _)).eqSymm

#print axioms table_mul_read
#print axioms table_mul_sequence

end LeanProofs.IPRA.Algebra.DividedPowers
