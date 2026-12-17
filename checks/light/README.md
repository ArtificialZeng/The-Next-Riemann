# Reproduce the two checks

The recorded runs used CPython 3.13.5, SymPy 1.13.3 and SciPy 1.15.3. Use a fresh virtual environment from the root of the repository.

~~~sh
python -m pip install sympy==1.13.3 scipy==1.15.3
python -I checks/light/geometry.py
python -I checks/light/packet.py
~~~

[Geometry output](geometry.txt) and [packet output](packet.txt) include SHA-256 hashes of the programs and their inputs. Checkouts that convert line endings will change byte hashes. The runs do not use random sampling.

- Geometry compares the duplicated volume from chord integration with an endpoint lens calculation symbolically and at 36 rational parameter pairs. It also evaluates projected disk overlaps at four station spacings by changing the order of integration. The second calculation uses floating point quadrature with absolute tolerance 1e-12, relative tolerance 1e-11 and a cross-check threshold of 1e-10. Only the long-time volume coefficient enters that comparison.
- The packet calculation checks an exact squared derivative norm ratio in two ways, once with a radial Laplacian and once with a Hessian polynomial. The probabilities and prefactors printed afterward are floating point illustrations.

These checks do not optimize over control protocols. They test the geometry and one step of the [lower bound](../../conjectures/02-pulses.md). They cannot certify the [conjecture](../../conjectures/02-light.md).
