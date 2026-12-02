import OMAReductions.R_oeis_a003327_R1_H2_R1
import Mathlib


/-! Each `n ≤ 7373170280034` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a003327_R1_H2_R1.H1 := by
  intro n h0 h1 h2 hN
  interval_cases n <;> try omega
  · exact ⟨816, 9819, 748, 9640, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1050, 10540, 319, 8916, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1856, 9960, 454, 9489, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3466, 9827, 1608, 9514, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 10190, 54, 9270, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨471, 10484, 257, 8975, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1559, 9967, 271, 9488, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2050, 10815, 288, 8622, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2237, 9831, 948, 9601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨848, 9889, 246, 9572, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 9894, 616, 9566, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨866, 9981, 161, 9480, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2815, 10931, 15, 8479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1703, 11024, 24, 8414, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1174, 9760, 638, 9697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨645, 9762, 514, 9699, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1219, 9882, 579, 9575, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1682, 10479, 1056, 8962, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2016, 10227, 63, 9220, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨514, 10365, 349, 9095, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2328, 9773, 706, 9661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3226, 10136, 1644, 9220, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨436, 9948, 259, 9514, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1390, 9913, 286, 9544, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨578, 9736, 103, 9726, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨899, 9770, 140, 9691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3065, 9810, 2193, 9523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1052, 9772, 882, 9684, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨534, 9850, 181, 9612, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨668, 10236, 515, 9224, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1348, 11864, 1074, 7513, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1012, 10920, 526, 8527, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨799, 10147, 478, 9313, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 9853, 373, 9607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1909, 10227, 150, 9222, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1421, 10926, 960, 8512, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2143, 9800, 302, 9644, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2283, 10627, 505, 8806, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1537, 10336, 813, 9113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1003, 11510, 279, 7909, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1613, 9860, 1233, 9582, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1101, 9755, 63, 9705, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨833, 10117, 665, 9342, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1384, 10005, 276, 9452, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨275, 11643, 33, 7768, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1448, 9763, 60, 9694, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨735, 10150, 199, 9311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨734, 9927, 647, 9533, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2608, 10187, 1212, 9223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 11745, 152, 7657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨921, 10496, 409, 8961, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2066, 9862, 790, 9578, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1307, 9767, 253, 9691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, 10629, 645, 8824, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨76, 10106, 23, 9356, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, 9794, 368, 9660, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1344, 9827, 114, 9631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1543, 9986, 681, 9466, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2594, 10889, 381, 8529, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1143, 9815, 787, 9641, by norm_num, by norm_num, by norm_num⟩
