import OMAReductions.R_oeis_a285796_R1

-- Credit: @mengxiaoz

namespace MoebiusSumCertificate

private def leftSummand (n : ℕ) : ℕ :=
  ([1, 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 51, 55, 57].find?
    fun a => decide (ArithmeticFunction.moebius (n - a) = 1)).getD 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ i : Fin 918,
    let n := i.val + 83
    let a := leftSummand n
    0 < a ∧ a < n ∧ ArithmeticFunction.moebius a = 1 ∧
      ArithmeticFunction.moebius (n - a) = 1 := by
  decide +kernel

end MoebiusSumCertificate

theorem OMA.solution : OMA.R_oeis_a285796_R1.H1 := by
  intro n hlo hhi
  let i : Fin 918 := ⟨n - 83, by omega⟩
  have hi : i.val + 83 = n := by dsimp [i]; omega
  have h := MoebiusSumCertificate.checked i
  dsimp only at h
  rw [hi] at h
  exact ⟨MoebiusSumCertificate.leftSummand n, n - MoebiusSumCertificate.leftSummand n,
    h.1, by have := h.2.1; omega, by have := h.2.1; omega, h.2.2.1, h.2.2.2⟩
