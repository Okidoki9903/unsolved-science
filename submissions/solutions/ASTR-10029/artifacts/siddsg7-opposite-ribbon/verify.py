#!/usr/bin/env python3
"""Compare matched opposite azimuths in 36 IBEX flux maps."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import zipfile

import numpy as np
from scipy.interpolate import RegularGridInterpolator
from scipy.optimize import least_squares
from scipy.special import sph_harm_y

ARCHIVES = {
    "ram.zip": "e88709e1c2ee7628a64f179dddcc8575ec98275594b7c84deb4c4e7cbbd0aa4f",
    "anti.zip": "8c92a6d70c1e3c75931099b21c0e1d046c070f733400866d8b6ea8875f7bd579",
}
COLAT = np.arange(56, 98.0001, .5)
AZIMUTH = np.arange(0, 360, 5)
LONGITUDES = np.arange(3, 360, 6)
LATITUDES = np.arange(-87, 90, 6)
ENERGIES = range(2, 5)
TWO_ERAS = [2009,2010,2011,2017,2018,2019]

def unit(longitude, latitude):
    lon, lat = np.deg2rad(longitude), np.deg2rad(latitude)
    return np.stack((np.cos(lat)*np.cos(lon), np.cos(lat)*np.sin(lon), np.sin(lat)), axis=-1)

AXIS = unit(218.33,40.38)
NORTH = unit(218.33,40.38+90)
EAST = unit(218.33+90,0)
AZ_RAD = np.deg2rad(AZIMUTH)
TANGENTS = np.cos(AZ_RAD)[:,None]*NORTH + np.sin(AZ_RAD)[:,None]*EAST

def sky_vectors(radii):
    r = np.deg2rad(radii)[...,None]
    return np.cos(r)*AXIS + np.sin(r)*TANGENTS[:,None,:]

def spherical(vector):
    return (np.arctan2(vector[...,1],vector[...,0]) % (2*np.pi),
            np.arcsin(np.clip(vector[...,2],-1,1)))

def harmonic_matrix(longitude, latitude, labels):
    rows = []
    for degree,m in labels:
        c = sph_harm_y(degree,abs(m),np.pi/2-latitude,longitude)
        if m==0: rows.append(c.real)
        else: rows.append((1 if m % 2 == 0 else -1)*np.sqrt(2)*(c.real if m>0 else c.imag))
    return np.stack(rows,axis=-1)

def peak(values):
    index = np.argmax(values,axis=1)
    rows = np.arange(len(index))
    valid = (index > 0)&(index < len(COLAT)-1)
    j = np.clip(index,1,len(COLAT)-2)
    a,b,c = values[rows,j-1],values[rows,j],values[rows,j+1]
    with np.errstate(divide='ignore', invalid='ignore'):
        correction = (a-c)/(2*(a-2*b+c))*(COLAT[1]-COLAT[0])
    angle = np.where(valid, COLAT[index]+correction, np.nan)
    return angle, b, valid

def basis_at_archive_pixels():
    lo, la = np.meshgrid(LONGITUDES, LATITUDES)
    return np.deg2rad(lo.ravel()),np.deg2rad(la.ravel())

def data(archive, prefix, name):
    cols = (0, 1, 2) if '_coeff_' in name else None
    return np.loadtxt(io.BytesIO(archive.read(prefix+name+'.txt')),usecols=cols)

def fit_circle(radius, mask):
    u = sky_vectors(np.nan_to_num(radius,nan=75)[:,None])[:,0,:]
    selected = u[mask]
    def pred(p):
        direction = unit(p[0],p[1])
        return np.rad2deg(np.arccos(np.clip(selected @ direction,-1,1)))-p[2]
    best = least_squares(pred,[218.33,40.38,75],bounds=([170,0,60],[270,75,95]))
    return best.x, pred(best.x)

def summarize(r1,r2,holes=None):
    n = len(r1)//2
    both = np.isfinite(r1)&np.isfinite(r2)
    if holes is not None: both &= holes
    pair = both[:n]&both[n:]
    d = r2-r1
    even = (d[:n]+d[n:])/2
    odd = (d[:n]-d[n:])/2
    z1,res1=fit_circle(r1,np.r_[pair,pair])
    z2,res2=fit_circle(r2,np.r_[pair,pair])
    axis1,axis2=unit(*z1[:2]),unit(*z2[:2])
    delta = np.rad2deg(np.arccos(np.clip(axis1@axis2,-1,1)))
    shift = np.rad2deg(np.arccos(np.clip(np.stack([axis1,axis2])@AXIS,-1,1)))
    def circle_even(pars):
        longitude,latitude,radius=pars
        origin = unit(longitude,latitude)
        length = np.sqrt((origin@AXIS)**2 + (TANGENTS[:n]@origin)**2)
        return np.rad2deg(np.arccos(np.clip(np.cos(np.deg2rad(radius))/length,-1,1)))
    resid = even - (circle_even(z2)-circle_even(z1))
    exact_center_bound = np.sum(np.abs(np.array([z1[2],z2[2]]) - np.rad2deg(np.arccos(
        np.cos(np.deg2rad([z1[2],z2[2]]))/np.cos(np.deg2rad(shift))))))
    return dict(max_pair_center_contribution=float(exact_center_bound), pairs=int(pair.sum()),circle_rate=float(z2[2]-z1[2]),center_shift=float(delta),
                fixed_axis_offset=shift.tolist(),
                even_average=float(np.mean(even[pair])), even_spread=float(np.ptp(even[pair])),
                odd_rms=float(np.sqrt(np.mean(odd[pair]**2))),
                even_residual_rms=float(np.sqrt(np.mean(resid[pair]**2))),
                even_residual_ptp=float(np.ptp(resid[pair])),
                circle_rms=[float(np.std(res1)),float(np.std(res2))],
                center_first=z1.tolist(),center_last=z2.tolist()), resid, pair

def mean_peak_gradient(values, basis, keep):
    """Derivative conditional on the grid peak indices used in the quadratic fit."""
    rows = np.flatnonzero(keep)
    index = np.argmax(values[keep], axis=1)
    assert np.all((index > 0) & (index < len(COLAT)-1))
    a,b,c = [values[rows,index+offset] for offset in (-1,0,1)]
    A,B,C = [basis[rows,index+offset,:] for offset in (-1,0,1)]
    denominator = (a-2*b+c)[:,None]
    numerator = (a-c)[:,None]
    gradient = ((A-C)*denominator - numerator*(A-2*B+C))/denominator**2
    return gradient.mean(axis=0)*(COLAT[1]-COLAT[0])/2


def radius_control():
    # Directly project paired crossings of two synthetic circles and compare with
    # the analytic result for the displacement from the fixed diagnostic axis.
    for delta,radius in [(0,75),(2,72),(6,78),(12,70)]:
        center = AXIS*np.cos(np.deg2rad(delta))+NORTH*np.sin(np.deg2rad(delta))
        A = center@AXIS
        B = TANGENTS@center
        theta = np.arctan2(B,A)
        radii = np.rad2deg(theta+np.arccos(np.cos(np.deg2rad(radius))/np.hypot(A,B)))
        points = sky_vectors(radii[:,None])[:,0,:]
        assert np.max(np.abs(points@center-np.cos(np.deg2rad(radius))))<2e-15
        even = (radii[:36]+radii[36:])/2
        formula = np.rad2deg(np.arccos(np.cos(np.deg2rad(radius))/np.hypot(A,B[:36])))
        assert np.max(np.abs(even-formula))<3e-14
    return 4*len(AZIMUTH)


def run(root):
    for name, digest in ARCHIVES.items():
        with (root / name).open("rb") as archive:
            assert hashlib.file_digest(archive, "sha256").hexdigest() == digest
    sources = [(root/'ram.zip',"ram"),(root/'anti.zip',"antiram")]
    longitude,latitude=spherical(sky_vectors(COLAT[None,:]))
    pixel_lo,pixel_la=basis_at_archive_pixels()
    per={}
    largest_replay_difference=0.
    for path,key in sources:
        with zipfile.ZipFile(path) as archive:
            prefix=f'hvset_tabular_{key}_cg/'
            first=data(archive,prefix,'rib_ylm_coeff_2009_esa_2')
            labels=first[:,:2].astype(int)
            if not per:
                basis=harmonic_matrix(longitude,latitude,labels)
                archive_basis=harmonic_matrix(pixel_lo,pixel_la,labels)
            tab=data(archive,prefix,'matrix_y')
            assert np.all(np.sum(archive_basis*tab,axis=0)>0)
            spec={}
            for energy in ENERGIES:
                spec[energy]={}
                for year in TWO_ERAS:
                    record=data(archive,prefix,f'rib_ylm_coeff_{year}_esa_{energy}')
                    assert np.array_equal(labels,record[:,:2])
                    grid=data(archive,prefix,f'rib_flux_{year}_esa_{energy}')
                    coeff=record[:,2]
                    replay=(tab@coeff).reshape(grid.shape)
                    difference = np.max(np.abs(replay-grid))
                    largest_replay_difference=max(largest_replay_difference,difference)
                    assert difference < .09
                    observed=basis@coeff
                    periodic_grid=np.column_stack((grid[:,-1],grid,grid[:,0]))
                    interpolator=RegularGridInterpolator(
                        (LATITUDES,np.r_[-3,LONGITUDES,363]),periodic_grid,
                        method='linear',bounds_error=False,fill_value=None)
                    sampled=interpolator(np.stack([np.rad2deg(latitude),np.rad2deg(longitude)],axis=-1))
                    covariance=data(archive,prefix,f'rib_ylm_mat_{year}_esa_{energy}')
                    assert covariance.shape==(529,529)
                    assert np.max(np.abs(covariance-covariance.T)) < 2e-5
                    spec[energy][year]=dict(continuous=observed,raster=sampled,covariance=covariance)
            per[key]=spec
    records={}
    for energy in ENERGIES:
        records[energy]={}
        for mode in ("continuous","raster"):
            means, curves = {}, {}
            for key,mode_data in per.items():
                values=mode_data[energy]
                means[key]=[np.mean([values[year][mode] for year in epoch],axis=0)
                            for epoch in (TWO_ERAS[:3], TWO_ERAS[3:])]
                curves[key]=[peak(profile) for profile in means[key]]
            common=np.all([curve[2] for curve_pair in curves.values() for curve in curve_pair],axis=0)
            # Both groups of fits use the same azimuths for each sampled representation.
            per_view={}
            residuals=[]
            for key,(first,second) in curves.items():
                measures,resid,pair = summarize(first[0], second[0], common)
                residuals.append(resid)
                if mode=="continuous":
                    view_se = []
                    for profile,epoch in zip(means[key],(TWO_ERAS[:3],TWO_ERAS[3:])):
                        g = mean_peak_gradient(profile,basis,np.r_[pair,pair])
                        cov = sum(per[key][energy][year]["covariance"] for year in epoch)/9
                        variance = float(g@cov@g)
                        assert variance>=0
                        view_se.append(float(np.sqrt(variance)))
                    measures["mean_pair_difference_conditional_se"] = float(np.hypot(*view_se))
                measures["matched_pair_angles_deg"] = AZIMUTH[:36][pair].tolist()
                measures["even_profile_deg"] = np.round(resid[pair],9).tolist()
                per_view[key]=measures
            p,q = (r[pair] for r in residuals)
            records[energy][mode] = {
                "views": per_view, "matched_pairs":int(pair.sum()),
                "residual_profile_correlation":float(np.corrcoef(p,q)[0,1]),
                "rms_difference_between_views":float(np.sqrt(np.mean((p-q)**2))),
                "same_sign_residual_pairs":int(np.sum(np.sign(p)==np.sign(q))),
            }
    return {"spherical_controls":radius_control(),"annual_maps_replayed":36,
            "max_flux_replay_difference":largest_replay_difference, "results":records}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive_directory", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("Enable Python assertions")
    print(json.dumps(run(args.archive_directory), indent=2))
