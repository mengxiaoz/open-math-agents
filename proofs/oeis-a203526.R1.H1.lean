import OMAReductions.R_oeis_a203526_R1

-- Credit: @mengxiaoz

open OMA.S_oeis_a203526

namespace PrimeSumCertificate

private def primeAt (i : ℕ) : ℕ :=
  #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
    61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
    131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199, 211, 223, 227, 229, 233].getD i 0

-- Certify both primality and rank, so each entry agrees with the original nth prime.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem table_valid : ∀ i : Fin 51,
    (primeAt i.val).Prime ∧ Nat.count Nat.Prime (primeAt i.val) = i.val := by
  decide +kernel

private theorem table_eq (i : ℕ) (hi : i ≤ 50) : f i = primeAt i := by
  obtain ⟨hp, hc⟩ := table_valid ⟨i, by omega⟩
  exact (congrArg (Nat.nth Nat.Prime) hc.symm).trans (Nat.nth_count hp)

private def numerator (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Ico 1 k, (primeAt k + primeAt j)

private theorem numerator_eq (n : ℕ) (hn : n ≤ 50) : v n = numerator n := by
  unfold v numerator
  refine Finset.prod_congr rfl fun k hk => ?_
  refine Finset.prod_congr rfl fun j hj => ?_
  have hk' := (Finset.mem_Icc.mp hk).2
  have hj' := (Finset.mem_Ico.mp hj).2
  rw [table_eq k (by omega), table_eq j (by omega)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem divisible : ∀ i : Fin 51, d i.val ∣ numerator i.val := by
  decide +kernel

end PrimeSumCertificate

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n _ hn
  rw [PrimeSumCertificate.numerator_eq n hn]
  exact PrimeSumCertificate.divisible ⟨n, by omega⟩
