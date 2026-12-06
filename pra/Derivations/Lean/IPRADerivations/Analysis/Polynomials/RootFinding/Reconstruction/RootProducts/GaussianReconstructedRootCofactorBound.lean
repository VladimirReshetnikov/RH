import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructedDerivativeAtRoot
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteUpperProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalStability

/-! # Size bounds for the actual reconstructed root cofactors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianReconstructedRootCofactorBound

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalDeflation (remaining)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalFiniteUpperProduct (factorsBounded uniform_product_bound)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalProductWitness (factorBody factor_at)
open GaussianRationalReciprocal (bound_congr bounded_difference_one)
open GaussianRationalReconstruction
  (factors factors_zero factors_succ suffix suffix_evaluation)
open GaussianRationalStability (pointsBounded point_bound_at subst_pointsBounded)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "factorData" => GaussianRationalProductWitness.data

private def foldReadback (L m z k : PTm n) : Fm PTm n :=
  factors L m z k ≐ qprod factorBody k (factorData L m z)

ipra_subst foldReadback

/-- The reverse reconstruction uses the same bounded factor program
as the ordinary finite product, with its selected order preserved. -/
theorem factors_as_product (L m z k : PTm n) : Γ ⊢[PRAAx] foldReadback L m z k := by
  let sh (u : PTm n) := Syn.shift u
  have all : Γ ⊢[PRAAx] .all (foldReadback (sh L) (sh m) (sh z) (var 0)) := by
    ipra_qfind [sh, subst_foldReadback]
    · exact (factors_zero L m z).eqTrans (product_zero _ _).eqSymm
    · let i : PTm (n+1) := var 0
      let Δ := foldReadback (sh L) (sh m) (sh z) i :: Γ.map Fm.shift
      have e := factors_succ (Γ := Δ) (sh L) (sh m) (sh z) i
      exact e.eqTrans
        ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
          ((qmul_congr (Prf.hyp0 : Δ ⊢[PRAAx] foldReadback (sh L) (sh m) (sh z) i)
            (factor_at (sh L) (sh m) (sh z) i).eqSymm).eqTrans (product_succ _ _ _).eqSymm))
  ipra_simpa_inst [sh, subst_foldReadback] using all.allE k

/-- Every suffix value at a bounded point is governed by the finite
power of the same bound on the original pair differences. -/
theorem suffix_value_bound (L m z k R : PTm n)
    (hm : Γ ⊢[PRAAx] length L ≐ m)
    (hL : Γ ⊢[PRAAx] pointsBounded L R one)
    (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] bounded (evaluate (suffix L m k) z) (pw (R+R) (remaining m k)) one := by
  let N := remaining m k
  have caps : Γ ⊢[PRAAx] factorsBounded factorBody N (factorData L m z) (R+R) one := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
    let j := monus (sh m) (succ (var 0))
    have len : Δ ⊢[PRAAx] length (sh L) ≐ sh m := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, Fm.subst_eq, Foundations.SequenceComposition.subst_length] using hm.shift.wk
    have points : Δ ⊢[PRAAx] pointsBounded (sh L) (sh R) one := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_pointsBounded, PTm.subst_succ, PTm.subst_zero] using hL.shift.wk
    have bound : Δ ⊢[PRAAx] lt (var 0) (sh m) :=
      lt_of_lt_of_le Prf.hyp0 (by
        have prior : Γ ⊢[PRAAx] le N m := Common.monus_le_self _ _
        simpa only [Δ, sh, Fm.shift, Syn.shift, subst_le] using prior.shift.wk)
    have ji : Δ ⊢[PRAAx] lt j (length (sh L)) :=
      lt_congr (.eqRefl _) len.eqSymm (Common.monus_succ_lt _ _ bound)
    have zb : Δ ⊢[PRAAx] bounded (sh z) (sh R) one := (GaussianRationalMetric.shift_bounded_one hz).wk
    have factor := bounded_difference_one zb (point_bound_at (sh L) (sh R) one j points ji)
    simpa only [Δ, sh, j, N, Syn.shift, GaussianRationalProductWitness.subst_data, PTm.subst_add,
      PTm.subst_succ, PTm.subst_zero] using
      bound_congr (factor_at (sh L) (sh m) (sh z) (var 0)).eqSymm (.eqRefl _) (.eqRefl _) factor
  have product := uniform_product_bound factorBody N (factorData L m z) (R+R) one (le_refl one) caps
  have eq := (suffix_evaluation (Γ := Γ) L m z k).eqTrans (factors_as_product L m z N)
  exact bound_congr eq.eqSymm (.eqRefl _) (GaussianPolynomialPerturbation.one_power N) product

end LeanProofs.IPRA.Analysis.GaussianReconstructedRootCofactorBound
